import FormalDerivativeCollatz.ReciprocalMass

/-! A finite simple path need not stay injective after its endpoint.
For a shift by k, discard at most the last k positions of the path. -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {n L : ℕ}

theorem prefix_visit_bound (hi : Set.InjOn (fun j => shortcut^[j] n) (Set.Iio L))
    (s : Finset ℕ) (hs : s ⊆ range L) (r : ℕ)
    (hu : ∀ j ∈ s, shortcut^[j] n < 32 ^ r) :
    s.card ≤ 3 * 31 ^ r + 5 * r := by
  let f := fun j => shortcut^[j] n
  let t := s.filter fun j => 5*r + j < L
  have ht : t ⊆ s := filter_subset _ _
  have htail : s \ t ⊆ Ico (L-5*r) L := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    have h := mem_range.mp (hs hj)
    have h' : ¬ 5*r + j < L := fun hjl => hj' (mem_filter.mpr ⟨hj,hjl⟩)
    exact mem_Ico.mpr ⟨by omega,h⟩
  have hc := card_le_card htail
  rw [Nat.card_Ico] at hc
  have hinj : Set.InjOn (shortcut^[5*r]) (↑(t.image f) : Set ℕ) := by
    intro y hy z hz he
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hz
    change shortcut^[5*r] (shortcut^[i] n) = shortcut^[5*r] (shortcut^[j] n) at he
    rw [← iterate_add_apply,← iterate_add_apply] at he
    have hij : 5*r + i = 5*r + j :=
      hi (mem_filter.mp hi').2 (mem_filter.mp hj').2 he
    exact congrArg f (Nat.add_left_cancel hij)
  have hv := shortcut_visit_bound (t.image f) r (by
    intro y hy
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (hu i (ht hi'))) hinj
  have hf : Set.InjOn f (↑t : Set ℕ) := hi.mono (by
    intro i hi'
    exact mem_range.mp (hs (ht hi')))
  rw [card_image_of_injOn hf] at hv
  have := card_sdiff_add_card_eq_card ht
  omega

private theorem prefix_shell (hi : Set.InjOn (fun j => shortcut^[j] n) (Set.Iio L))
    (s : Finset ℕ) (hs : s ⊆ range L) (p : ℕ)
    (hl : ∀ j ∈ s, 32 ^ p ≤ shortcut^[j] n)
    (hu : ∀ j ∈ s, shortcut^[j] n < 32 ^ (p+1)) :
    ∑ j ∈ s, (shortcut^[j] n : ℝ)⁻¹ ≤ 98 * (31/32 : ℝ) ^ p := by
  have hc := prefix_visit_bound hi s hs (p+1) hu
  have hp : p + 1 ≤ 31 ^ p := Nat.lt_pow_self (by decide)
  rw [pow_succ] at hc
  have hb : s.card ≤ 98 * 31 ^ p := by omega
  calc
    _ ≤ ∑ _j ∈ s, ((32 : ℝ) ^ p)⁻¹ := by
      apply sum_le_sum
      intro j hj
      have hjp : 0 < shortcut^[j] n := lt_of_lt_of_le (by positivity) (hl j hj)
      apply (inv_le_inv₀ (by exact_mod_cast hjp) (by positivity)).mpr
      exact_mod_cast hl j hj
    _ = (s.card : ℝ) * ((32 : ℝ) ^ p)⁻¹ := by simp
    _ ≤ (98 * (31 : ℝ) ^ p) * ((32 : ℝ) ^ p)⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
    _ = _ := by rw [div_pow]; ring

private theorem prefix_shells (hi : Set.InjOn (fun j => shortcut^[j] n) (Set.Iio L))
    (d p : ℕ) {s : Finset ℕ} (hs : s ⊆ range L)
    (hl : ∀ j ∈ s, 32 ^ p ≤ shortcut^[j] n)
    (hu : ∀ j ∈ s, shortcut^[j] n < 32 ^ (p+d)) :
    ∑ j ∈ s, (shortcut^[j] n : ℝ)⁻¹ ≤ 3136 * (31/32 : ℝ) ^ p := by
  induction d generalizing s p with
  | zero =>
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj =>
      (hu j hj).not_ge (hl j hj)
    rw [he,sum_empty]
    positivity
  | succ d ih =>
    let t := s.filter fun j => shortcut^[j] n < 32 ^ (p+1)
    have ht : t ⊆ s := filter_subset _ _
    have h₁ := prefix_shell hi t (ht.trans hs) p (fun j hj => hl j (ht hj))
      (fun _ hj => (mem_filter.mp hj).2)
    have h₂ := ih (p+1) (s := s \ t) (sdiff_subset.trans hs) (fun j hj => by
      obtain ⟨hm,hnt⟩ := mem_sdiff.mp hj
      exact le_of_not_gt (fun h => hnt (mem_filter.mpr ⟨hm,h⟩))) (by
        rw [show p+1+d = p+d.succ by omega]
        exact fun j hj => hu j (mem_sdiff.mp hj).1)
    rw [← sum_sdiff ht]
    exact (add_le_add h₂ h₁).trans_eq (by rw [pow_succ]; ring)

theorem prefix_reciprocal_tail (hi : Set.InjOn (fun j => shortcut^[j] n) (Set.Iio L))
    (s : Finset ℕ) (hs : s ⊆ range L) (p : ℕ)
    (hl : ∀ j ∈ s, 32 ^ p ≤ shortcut^[j] n) :
    ∑ j ∈ s, (shortcut^[j] n : ℝ)⁻¹ ≤ 3136 * (31/32 : ℝ) ^ p := by
  refine prefix_shells hi (s.sup fun j => shortcut^[j] n) p hs hl (fun j hj => ?_)
  have h : shortcut^[j] n ≤ s.sup fun i => shortcut^[i] n :=
    le_sup (f := fun i => shortcut^[i] n) hj
  exact lt_of_le_of_lt (h.trans (Nat.le_add_left _ _)) (Nat.lt_pow_self (by decide))

end FormalDerivativeCollatz
