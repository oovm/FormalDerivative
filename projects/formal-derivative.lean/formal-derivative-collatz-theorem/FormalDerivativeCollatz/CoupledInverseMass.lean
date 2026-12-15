import FormalDerivativeCollatz.CoupledInverseEdges

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical
noncomputable section

def invPoint (x : ℕ) : ℝ := invWeight x / invSize x

def invChoices (y : ℕ) : Finset ℕ := (range 18).filter (fun j => invAllowed y (j+1))

theorem invPoint_nonneg (x : ℕ) : 0 ≤ invPoint x := by
  unfold invPoint invSize
  positivity

theorem invPoint_factor (y a : ℕ) (hy : 0 < y) (ha : 0 < a) (hb : a ≤ 18)
    (h : invAllowed y a) :
    (invFactor a:ℝ) * invWeight (invChild y a) / invSize y ≤
      10000 * invPoint (invChild y a) := by
  have ho := Nat.odd_iff.mp (invChild_step ha h).2.1
  have hx : 0 < invSize (invChild y a) := invSize_pos (by omega)
  unfold invPoint
  rw [← mul_div_assoc,div_le_div_iff₀ (invSize_pos hy) hx]
  have hc := mul_le_mul_of_nonneg_right (invChild_size y a hb)
    (Nat.cast_nonneg (α := ℝ) (invWeight (invChild y a)))
  linarith only [hc]

theorem invPoint_row (y : ℕ) (hy : 0 < y) :
    101 * invPoint y ≤ 100 * ∑ j ∈ invChoices y, invPoint (invChild y (j+1)) := by
  have he : invRow y = ∑ j ∈ invChoices y,
      invFactor (j+1)*invWeight (invChild y (j+1)) := by
    unfold invChoices invRow
    rw [sum_filter]
  have hc : 10100 * (invWeight y:ℝ) ≤ (invRow y:ℝ) := by exact_mod_cast invRow_lower y
  have hd := div_le_div_of_nonneg_right hc (invSize_pos hy).le
  rw [he] at hd
  push_cast at hd
  rw [Finset.sum_div] at hd
  have hs := sum_le_sum (s := invChoices y) (fun j hj =>
    invPoint_factor y (j+1) hy (by omega) (mem_range.mp (mem_filter.mp hj).1)
      (mem_filter.mp hj).2)
  rw [← Finset.mul_sum] at hs
  rw [mul_div_assoc] at hd
  change 10100 * invPoint y ≤ _ at hd
  linarith only [hd.trans hs]

def invSet (P : ℕ → Prop) (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun y => Odd y ∧ y%3 ≠ 0 ∧ P y)

theorem mem_invSet {P : ℕ → Prop} {N y : ℕ} :
    y ∈ invSet P N ↔ y ≤ N ∧ Odd y ∧ y%3 ≠ 0 ∧ P y := by
  simp [invSet]

def invMass (P : ℕ → Prop) (N : ℕ) : ℝ := ∑ y ∈ invSet P N, invPoint y

theorem invMass_growth {P : ℕ → Prop} (hp : OrbitInvariant P) (N : ℕ) :
    101 * invMass P N ≤ 100 * invMass P (2^18*N) := by
  let S := (invSet P N).sigma (fun y => invChoices y)
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun p => invChild p.1 (p.2+1)
  have hi : Set.InjOn f ↑S := by
    rintro ⟨y,j⟩ hj ⟨z,k⟩ hk e
    obtain ⟨hy,hj⟩ := mem_sigma.mp hj
    obtain ⟨hz,hk⟩ := mem_sigma.mp hk
    obtain ⟨ey,ej⟩ := invChild_unique (mem_invSet.mp hy).2.1 (mem_invSet.mp hz).2.1
      (Nat.succ_pos j) (Nat.succ_pos k) (mem_filter.mp hj).2 (mem_filter.mp hk).2 e
    change y = z at ey
    subst z
    rw [Nat.succ.inj ej]
  have hsub : S.image f ⊆ invSet P (2^18*N) := by
    intro x hx
    obtain ⟨⟨y,j⟩,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,hj⟩ := mem_sigma.mp hj
    obtain ⟨hy,_,_,hP⟩ := mem_invSet.mp hy
    obtain ⟨hj,ha⟩ := mem_filter.mp hj
    obtain ⟨hs,ho,hu⟩ := invChild_step (Nat.succ_pos j) ha
    refine mem_invSet.mpr ⟨?_,ho,hu,(invChild_color hp (Nat.succ_pos j) ha).mpr hP⟩
    have hb := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show j+1 ≤ 18 from mem_range.mp hj)) hy
    apply le_trans _ hb
    rw [hs]
    exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) (Nat.le_succ _)
  have ht := sum_le_sum_of_subset_of_nonneg (f := invPoint) hsub
    (fun x _ _ => invPoint_nonneg x)
  rw [sum_image hi] at ht
  unfold S at ht
  rw [sum_sigma] at ht
  unfold invMass
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 100))
  rw [mul_sum]
  apply sum_le_sum
  intro y hy
  have := Nat.odd_iff.mp (mem_invSet.mp hy).2.1
  exact invPoint_row y (by omega)

end

end FormalDerivativeCollatz.Coupling
