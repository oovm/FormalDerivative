import FormalDerivativeCollatz.VisitCount

/-! The location of a short interval can be removed before counting.
The translated endpoint still records the odd-step count. -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem translated_many_odd (s : Finset ℕ) (b r : ℕ)
    (hs : s ⊆ Ico b (b+32^r)) (ho : ∀ n ∈ s, 3*r ≤ oddSteps (5*r) n) :
    s.card ≤ 31^r := by
  let f := fun n : ℕ => n % 2^(5*r)
  have hsmall (n : ℕ) (hn : n ∈ s) : n < b+2^(5*r) := by
    rw [pow_mul]; exact (mem_Ico.mp (hs hn)).2
  have hi : Set.InjOn f (s : Set ℕ) := by
    intro i hi j hj he
    have hm : i ≡ j [MOD 2^(5*r)] := he
    have li := (mem_Ico.mp (hs hi)).1
    have lj := (mem_Ico.mp (hs hj)).1
    have ui := hsmall i hi
    have uj := hsmall j hj
    rcases lt_trichotomy i j with h|h|h
    · have := hm.add_le_of_lt h; omega
    · exact h
    · have := hm.symm.add_le_of_lt h; omega
  rw [← card_image_of_injOn hi]
  apply many_odd_card _ r
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    apply mem_range.mpr
    change i % 2^(5*r) < 32^r
    rw [pow_mul]; exact Nat.mod_lt _ (by positivity)
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have he := (shortcut_lift (5*r) (f i) (i / 2^(5*r))).1
    unfold f at he ⊢
    rw [Nat.mod_add_div] at he
    exact (ho i hi).trans_eq he

private def packed (k u : ℕ) := 2*3^oddSteps k u + shortcut^[k] u

private theorem packed_bounds {k u : ℕ} (hu : u < 2*2^k) :
    2*3^oddSteps k u ≤ packed k u ∧ packed k u < 5*3^oddSteps k u := by
  have hv : shortcut^[k] u < 3*3^oddSteps k u := by
    suffices 2^k * shortcut^[k] u < 2^k * (3*3^oddSteps k u) from Nat.lt_of_mul_lt_mul_left this
    calc
      _ < _ := shortcut_affine_upper k u
      _ ≤ 3^oddSteps k u * (3*2^k) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  unfold packed; omega

private theorem packed_reflects {k u v : ℕ} (hu : u < 2*2^k) (hv : v < 2*2^k)
    (h : packed k u = packed k v) (q : ℕ) :
    shortcut^[k] (u+2^k*q) = shortcut^[k] (v+2^k*q) := by
  have sep (i j : ℕ) (hi : i < 2*2^k) (hj : j < 2*2^k)
      (hl : oddSteps k i < oddSteps k j) : packed k i < packed k j := by
    have ht := Nat.pow_le_pow_right (by decide : 0 < 3) hl
    rw [pow_succ] at ht
    have := (packed_bounds hi).2
    have := (packed_bounds hj).1
    omega
  have he : oddSteps k u = oddSteps k v := by
    rcases lt_trichotomy (oddSteps k u) (oddSteps k v) with hl|hl|hl
    · exact False.elim ((sep u v hu hv hl).ne h)
    · exact hl
    · exact False.elim ((sep v u hv hu hl).ne h.symm)
  unfold packed at h
  rw [he] at h
  rw [(shortcut_lift k u q).2,(shortcut_lift k v q).2,he,Nat.add_left_cancel h]

theorem translated_visit_bound (s : Finset ℕ) (b r : ℕ) (hs : s ⊆ Ico b (b+32^r))
    (hi : Set.InjOn (shortcut^[5*r]) (s : Set ℕ)) :
    s.card ≤ 31^r + 5*27^r := by
  let t := s.filter fun n => oddSteps (5*r) n ≤ 3*r
  have ht : t ⊆ s := filter_subset _ _
  have hh := translated_many_odd (s \ t) b r (sdiff_subset.trans hs) (by
    intro n hn
    obtain ⟨hm,hnt⟩ := mem_sdiff.mp hn
    exact le_of_not_ge (fun h => hnt (mem_filter.mpr ⟨hm,h⟩)))
  let q := b / 2^(5*r)
  let u := fun n : ℕ => n - 2^(5*r)*q
  have decomp (n : ℕ) (hn : n ∈ t) : u n < 2*2^(5*r) ∧ n = u n + 2^(5*r)*q := by
    have hl := Nat.mod_add_div b (2^(5*r))
    have hm := Nat.mod_lt b (by positivity : 0 < 2^(5*r))
    have hx := mem_Ico.mp (hs (ht hn))
    have hb : 2^(5*r) = 32^r := by rw [pow_mul]; rfl
    unfold u q
    omega
  let f := fun n => packed (5*r) (u n)
  have hf : Set.InjOn f (t : Set ℕ) := by
    intro i hi' j hj' he
    apply hi (ht hi') (ht hj')
    exact ((congrArg (shortcut^[5*r]) (decomp i hi').2).trans
      (packed_reflects (decomp i hi').1 (decomp j hj').1 he q)).trans
      (congrArg (shortcut^[5*r]) (decomp j hj').2.symm)
  have hl : t.image f ⊆ range (5*27^r) := by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    have he := (shortcut_lift (5*r) (u n) q).1
    rw [← (decomp n hn).2] at he
    have hp := Nat.pow_le_pow_right (by decide : 0 < 3)
      (he.symm.le.trans (mem_filter.mp hn).2)
    rw [pow_mul,show (3:ℕ)^3 = 27 by decide] at hp
    exact mem_range.mpr ((packed_bounds (decomp n hn).1).2.trans_le (Nat.mul_le_mul_left _ hp))
  have hc := card_le_card hl
  rw [card_image_of_injOn hf,card_range] at hc
  have := card_sdiff_add_card_eq_card ht
  omega

end FormalDerivativeCollatz
