import FormalDerivativeCollatz.CoupledTreeCount

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- A geometric estimate for any weight paid for by the chosen sources.
The decay rate may be strictly weaker than reciprocal height. -/
theorem entry_weight_shell {S : Set ℕ} (hs : ForwardSpine S)
    {A : Finset ℕ} {z v a : ℕ → ℕ} (hz : Set.InjOn z A)
    (he : ∀ i ∈ A, FirstEntry S (v i) (a i) (z i))
    {b : ℝ} (hb : 0 < b) {f : ℕ → ℝ} (r : ℕ)
    (hf : ∀ i ∈ A, f i ≤ (b^r)⁻¹) (hu : ∀ i ∈ A, v i < 32^(r+1)) :
    ∑ i ∈ A, f i ≤ 2139 * (31/b)^r := by
  have hh := entry_source_power hs hz he (r+1) hu
  calc
    _ ≤ ∑ _i ∈ A, (b^r)⁻¹ := sum_le_sum hf
    _ = A.card * (b^r)⁻¹ := by simp
    _ ≤ (69 * (31:ℝ)^(r+1)) * (b^r)⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
    _ = _ := by rw [div_pow, pow_succ]; ring

theorem entry_weight_tail {S : Set ℕ} (hs : ForwardSpine S)
    {A : Finset ℕ} {z v a : ℕ → ℕ} (hz : Set.InjOn z A)
    (he : ∀ i ∈ A, FirstEntry S (v i) (a i) (z i))
    {b : ℝ} (hb : 31 < b) {f : ℕ → ℝ}
    (hf : ∀ i ∈ A, ∀ r : ℕ, 32^r ≤ v i → f i ≤ (b^r)⁻¹)
    (p : ℕ) (hl : ∀ i ∈ A, 32^p ≤ v i) :
    ∑ i ∈ A, f i ≤ (2139 / (1-31/b)) * (31/b)^p := by
  have hp : 0 < b := by linarith
  have hq : 0 < 1-31/b := sub_pos.mpr ((div_lt_one hp).mpr hb)
  suffices aux : ∀ d q : ℕ, ∀ B : Finset ℕ, B ⊆ A → (∀ i ∈ B, 32^q ≤ v i) →
      (∀ i ∈ B, v i < 32^(q+d)) → ∑ i ∈ B, f i ≤ (2139 / (1-31/b)) * (31/b)^q by
    apply aux (A.sup v) p A Subset.rfl hl
    intro i hi
    exact lt_of_le_of_lt ((le_sup (f := v) hi).trans (Nat.le_add_left _ _))
      (Nat.lt_pow_self (by decide))
  intro d
  induction d with
  | zero =>
    intro q B _ h₁ h₂
    have hh : B = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => (h₂ i hi).not_ge (h₁ i hi)
    rw [hh, sum_empty]
    positivity
  | succ d ih =>
    intro q B hB h₁ h₂
    let C := B.filter fun i => v i < 32^(q+1)
    have hc : C ⊆ B := filter_subset _ _
    have ha := hc.trans hB
    have hs' := entry_weight_shell hs (hz.mono (show (C:Set ℕ) ⊆ ↑A from ha))
      (fun i hi => he i (ha hi)) hp (f := f) q
      (fun i hi => hf i (ha hi) q (h₁ i (hc hi))) (fun _ hi => (mem_filter.mp hi).2)
    have ht := ih (q+1) (B \ C) (sdiff_subset.trans hB) (by
      intro i hi
      obtain ⟨hm, hn⟩ := mem_sdiff.mp hi
      exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hm, h⟩)) (by
      rw [show q+1+d = q+d.succ by omega]
      exact fun i hi => h₂ i (mem_sdiff.mp hi).1)
    rw [← sum_sdiff hc]
    apply (add_le_add ht hs').trans_eq
    rw [pow_succ]
    field_simp
    <;> ring

end FormalDerivativeCollatz.Coupling
