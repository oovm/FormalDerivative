import FormalDerivativeElementary.PrimeBudget

/-! Three compatible sums isolate one prime direction. Each row allows its own
small correction, but the same correction across all rows has a sharp cost. -/
namespace FormalDerivativeElementary.PrimeDefect
open Finset
set_option autoImplicit false

noncomputable def corrected (t : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ p ∈ support a b, (1 + t p) * localDefect a b p

private theorem corrected_on (t : ℕ → ℝ) (a b : ℕ) {S : Finset ℕ}
    (h : support a b ⊆ S) :
    corrected t a b = ∑ p ∈ S, (1 + t p) * localDefect a b p := by
  apply sum_subset h
  intro p _ hp
  simp only [support, mem_union, not_or] at hp
  simp [localDefect, energy, Finsupp.notMem_support_iff.mp hp.1.1,
    Finsupp.notMem_support_iff.mp hp.1.2, Finsupp.notMem_support_iff.mp hp.2]

theorem local_three_rows {a b : ℕ} (hw : 0 < a+b) (p : ℕ) :
    localDefect a (b+(a+b)) p - localDefect a b p + localDefect b (a+b) p =
      if p = 2 then 2 * ((a+b : ℕ) : ℝ) * Real.log 2 else 0 := by
  unfold localDefect
  rw [show a + (b + (a+b)) = 2 * (a+b) by omega]
  have he : energy (2 * (a+b)) p = 2 * energy (a+b) p +
      (if p = 2 then 2 * ((a+b : ℕ) : ℝ) * Real.log 2 else 0) := by
    unfold energy
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hw.ne',
      Finsupp.add_apply, Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply]
    by_cases hp : p = 2
    · subst p; simp; ring
    · simp [hp, Ne.symm hp]; ring
  rw [he]
  ring

theorem corrected_three_rows (t : ℕ → ℝ) {a b : ℕ} (hw : 0 < a+b) :
    corrected t a (b+(a+b)) - corrected t a b + corrected t b (a+b) =
      (1+t 2) * (2 * ((a+b : ℕ) : ℝ) * Real.log 2) := by
  let S := insert 2 (support a (b+(a+b)) ∪ support a b ∪ support b (a+b))
  have h₁ : support a (b+(a+b)) ⊆ S := by intro p hp; simp [S,hp]
  have h₂ : support a b ⊆ S := by intro p hp; simp [S,hp]
  have h₃ : support b (a+b) ⊆ S := by intro p hp; simp [S,hp]
  rw [corrected_on t _ _ h₁, corrected_on t _ _ h₂, corrected_on t _ _ h₃,
    ← sum_sub_distrib, ← sum_add_distrib]
  simp_rw [← mul_sub, ← mul_add, local_three_rows hw, mul_ite, mul_zero]
  simp [S]

theorem shared_balance_iff {a b : ℕ} (hw : 0 < a+b) (r : ℝ) :
    (∃ t : ℕ → ℝ, (∀ p, |t p| ≤ r) ∧ corrected t a b = 0 ∧
      corrected t b (a+b) = 0 ∧ corrected t a (b+(a+b)) = 0) ↔ 1 ≤ r := by
  constructor
  · rintro ⟨t,h,h₁,h₂,h₃⟩
    have he := corrected_three_rows t hw
    rw [h₁,h₂,h₃,sub_zero,add_zero] at he
    have hp : 0 < 2 * ((a+b : ℕ) : ℝ) * Real.log 2 :=
      mul_pos (mul_pos two_pos (by exact_mod_cast hw)) (Real.log_pos (by norm_num))
    have ht := (mul_eq_zero.mp he.symm).resolve_right hp.ne'
    have h2 : t 2 = -1 := by linarith
    simpa [h2] using h 2
  · intro hr
    exact ⟨fun _ => -1, fun _ => by simpa using hr, by simp [corrected],
      by simp [corrected], by simp [corrected]⟩

/-- Even approximate balance costs a positive fraction of the output scale.
Only the correction on the isolated coordinate is needed. -/
theorem shared_residual {a b : ℕ} (hw : 0 < a+b) (t : ℕ → ℝ)
    {r : ℝ} (ht : |t 2| ≤ r) :
    (1-r) * (2 * ((a+b : ℕ) : ℝ) * Real.log 2) ≤
      |corrected t a (b+(a+b))| + |corrected t a b| + |corrected t b (a+b)| := by
  have hlo : 1-r ≤ 1+t 2 := by linarith [(abs_le.mp ht).1]
  have hpos : 0 < 2 * ((a+b : ℕ) : ℝ) * Real.log 2 :=
    mul_pos (mul_pos two_pos (by exact_mod_cast hw)) (Real.log_pos (by norm_num))
  refine (mul_le_mul_of_nonneg_right hlo hpos.le).trans ?_
  rw [← corrected_three_rows t hw, sub_eq_add_neg]
  exact add_le_add (add_le_add (le_abs_self _) (neg_le_abs _)) (le_abs_self _)

theorem shared_normalized_obstruction {a b : ℕ} (hw : 0 < a+b) (t : ℕ → ℝ)
    {r δ : ℝ} (ht : |t 2| ≤ r) (hd : 0 ≤ δ)
    (h₁ : |corrected t a b| ≤ δ * ((a+b : ℕ) : ℝ))
    (h₂ : |corrected t b (a+b)| ≤ δ * ((b+(a+b) : ℕ) : ℝ))
    (h₃ : |corrected t a (b+(a+b))| ≤ δ * ((a+(b+(a+b)) : ℕ) : ℝ)) :
    2 / 5 * (1-r) * Real.log 2 ≤ δ := by
  have h := (shared_residual hw t ht).trans (add_le_add (add_le_add h₃ h₁) h₂)
  push_cast at h
  have hp : 0 < (a : ℝ) + b := by exact_mod_cast hw
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [h, mul_nonneg hd (Nat.cast_nonneg a : 0 ≤ (a : ℝ))]

end FormalDerivativeElementary.PrimeDefect
