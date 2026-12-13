import FormalDerivativeSzpiro.MarkedRowPeak
import FormalDerivativeSzpiro.MarkedJetRow

/-! Expand a row before estimating it. The node contributes at most
the degree times its height, including the zero node. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Polynomial
open scoped Classical WithZero

variable {K I : Type*} [Field K] {d : ℕ}

noncomputable def rowCoeffs (d : ℕ) (P : I → K[X]) (a : I × Fin (d+1)) : K :=
  (P a.1).coeff a.2.val

theorem row_power_bound (v : AbsoluteValue K ℝ) (z : K) (k : Fin (d+1)) :
    v (z^k.val) ≤ Real.exp (Real.posLog (v (z^d))) := by
  rw [Real.posLog_eq_log_max_one (v.nonneg _),Real.exp_log (by positivity : 0 < max 1 (v (z^d))),
    map_pow,map_pow]
  rcases le_total (v z) 1 with h|h
  · exact (pow_le_one₀ (v.nonneg _) h).trans (le_max_left _ _)
  · exact (pow_le_pow_right₀ h (Nat.le_of_lt_succ k.isLt)).trans (le_max_right _ _)

theorem row_coeff_read [Fintype I] {P : I → K[X]} (hP : ∀ i, (P i).natDegree ≤ d)
    (z : K) (u : I → K) :
    (∑ a : I × Fin (d+1), rowCoeffs d P a * z^a.2.val * u a.1) =
      ∑ i, u i * eval z (P i) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : eval z (P i) = ∑ k : Fin (d+1), (P i).coeff k.val * z^k.val := by
    conv_lhs => rw [← jet_poly_coeff (hP i)]
    simp only [jetPoly,eval_finsetSum,eval_smul,eval_pow,eval_X,smul_eq_mul]
  rw [h,mul_comm,Finset.sum_mul]
  rfl

end FormalDerivative.Szpiro.FieldProfile.Line
