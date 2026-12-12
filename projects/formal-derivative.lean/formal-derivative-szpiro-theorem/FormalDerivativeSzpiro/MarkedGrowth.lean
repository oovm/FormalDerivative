import FormalDerivativeSzpiro.MarkedEval

/-! Linear growth of all rational tests at the height scale of the
same marked triple. Constants may depend on the test and the fixed field. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]
variable [NumberField K]
open Filter
open scoped RatFunc Polynomial

theorem parameter_le {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    logHeight₁ t ≤ logHeight (jac t) := by
  have he : jac t 0 / jac t 2 = t := by
    change (1/(t+1)) / (1/(t*(t+1))) = t
    field_simp
  have hp := logHeight_comp_le ![(0 : Fin 3),2] (jac t)
  have hc : jac t ∘ ![(0 : Fin 3),2] = ![jac t 0, jac t 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hc,← logHeight₁_div_eq_logHeight,he] at hp
  exact hp

theorem poly_growth (p : ℚ[X]) :
    ∃ C : ℝ, ∀ a : K,
      logHeight₁ (p.eval₂ (algebraMap ℚ K) a) ≤ C * (1+logHeight₁ a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A,hA⟩ := hp
    obtain ⟨B,hB⟩ := hq
    let D : ℝ := totalWeight K * Real.log 2
    refine ⟨D+A+B,fun a => ?_⟩
    rw [Polynomial.eval₂_add]
    have hd : 0 ≤ D := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    apply (logHeight₁_add_le _ _).trans
    have hmul := mul_nonneg hd (zero_le_logHeight₁ a)
    unfold D at *
    linarith [hA a,hB a]
  | monomial n c =>
    refine ⟨logHeight₁ (algebraMap ℚ K c) + (n:ℝ),fun a => ?_⟩
    rw [Polynomial.eval₂_monomial]
    apply (logHeight₁_mul_le _ _).trans
    rw [logHeight₁_pow]
    linarith [mul_nonneg (zero_le_logHeight₁ (algebraMap ℚ K c))
      (zero_le_logHeight₁ a),Nat.cast_nonneg (α := ℝ) n]

theorem rational_growth (f : ℚ⟮X⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : K,
      logHeight₁ (specialize a f) ≤ C * (1+logHeight₁ a) := by
  obtain ⟨A,hA⟩ := poly_growth (K := K) f.num
  obtain ⟨B,hB⟩ := poly_growth (K := K) f.denom
  refine ⟨max 0 (A+B),le_max_left _ _,fun a => ?_⟩
  rw [specialize,div_eq_mul_inv]
  apply (logHeight₁_mul_le _ _).trans
  rw [logHeight₁_inv]
  refine (add_le_add (hA a) (hB a)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem high_growth {t : ℕ → K} (hr : ∀ n, t n ≠ 0 ∧ t n+1 ≠ 0)
    (hh : Tendsto (fun n => logHeight (jac (t n))) atTop atTop) (f : ℚ⟮X⟯) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      logHeight₁ (specialize (t n) f) ≤ C * logHeight (jac (t n)) := by
  obtain ⟨C,hC,hf⟩ := rational_growth (K := K) f
  refine ⟨C*2,?_⟩
  filter_upwards [hh.eventually (eventually_ge_atTop 1)] with n hn
  rw [mul_assoc]
  apply (hf _).trans
  apply mul_le_mul_of_nonneg_left _ hC
  rw [two_mul]
  exact add_le_add hn (parameter_le (hr n).1 (hr n).2)

end FormalDerivative.Szpiro.FieldProfile.Line
