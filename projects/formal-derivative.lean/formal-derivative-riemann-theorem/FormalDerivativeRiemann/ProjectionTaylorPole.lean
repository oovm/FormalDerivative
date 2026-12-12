import FormalDerivativeRiemann.TaylorPole

/-!
# 投影的 Hasse 展开在所有真实位置上的极点控制

分母方程和最小多项式逐次给出简根，逆导数的极点由同一个有效除子支付。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative PowerSeries
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

theorem linearTaylorPoles_of_quotient {u v w : PowerSeries K} (hu : LinearTaylorPoles F u)
    (hv : LinearTaylorPoles F v) (hv0 : constantCoeff v ≠ 0) (he : v*w = u) :
    LinearTaylorPoles F w := by
  let p := Polynomial.C v * Polynomial.X - Polynomial.C u
  apply linearTaylorPoles_of_simple_root p
  · intro i
    unfold p
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
      sub_eq_add_neg]
    have hz : LinearTaylorPoles F (0 : PowerSeries K) := by simpa using linearTaylorPoles_C F (0 : K)
    have ho : LinearTaylorPoles F (1 : PowerSeries K) := by simpa using linearTaylorPoles_C F (1 : K)
    exact (hv.mul (by split <;> assumption)).add (LinearTaylorPoles.neg (by split <;> assumption))
  · simp [p, he]
  · simpa [p] using hv0

variable (F) (σ : K →+* PowerSeries K)

private theorem linearTaylorPoles_ratFunc
    (h0 : ∀ a : K, constantCoeff (σ a) = a)
    (hx : σ (algebraMap F⟮X⟯ K RatFunc.X) =
      C (algebraMap F⟮X⟯ K RatFunc.X) + X)
    (hc : ∀ c : F, σ (algebraMap F⟮X⟯ K (RatFunc.C c)) =
      C (algebraMap F⟮X⟯ K (RatFunc.C c))) (r : F⟮X⟯) :
    LinearTaylorPoles F (σ (algebraMap F⟮X⟯ K r)) := by
  let ι := algebraMap F[X] F⟮X⟯
  let j := algebraMap F⟮X⟯ K
  have hpoly (p : F[X]) : LinearTaylorPoles F (σ (j (ι p))) := by
    unfold j ι
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, map_add]
      exact hp.add hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, map_mul, map_pow, map_mul, map_pow, hc, hx]
      exact (linearTaylorPoles_C F _).mul (((linearTaylorPoles_C F _).add (linearTaylorPoles_X F)).pow n)
  induction r using RatFunc.induction_on with
  | f p q hq =>
    have hne : ι q ≠ 0 := RatFunc.algebraMap_ne_zero hq
    apply linearTaylorPoles_of_quotient (hpoly p) (hpoly q)
    · rw [h0]
      exact (map_ne_zero_iff j (algebraMap F⟮X⟯ K).injective).mpr hne
    · change σ (j (ι q)) * σ (j (ι p / ι q)) = σ (j (ι p))
      rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hne]

/-- 对每个固定函数，所有阶的系数都在 L((n+1)D) 中。D 与 n 无关。 -/
theorem linearTaylorPoles_projection
    (h0 : ∀ a : K, constantCoeff (σ a) = a)
    (hx : σ (algebraMap F⟮X⟯ K RatFunc.X) =
      C (algebraMap F⟮X⟯ K RatFunc.X) + X)
    (hc : ∀ c : F, σ (algebraMap F⟮X⟯ K (RatFunc.C c)) =
      C (algebraMap F⟮X⟯ K (RatFunc.C c))) (a : K) :
    LinearTaylorPoles F (σ a) := by
  let φ := σ.comp (algebraMap F⟮X⟯ K)
  let p := minpoly F⟮X⟯ a
  apply linearTaylorPoles_of_simple_root (p.map φ)
  · intro i
    rw [Polynomial.coeff_map]
    exact linearTaylorPoles_ratFunc F σ h0 hx hc _
  · unfold φ p
    rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  · have hs : p.Separable := Algebra.IsSeparable.isSeparable F⟮X⟯ a
    unfold φ
    rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, h0]
    exact hs.aeval_derivative_ne_zero (minpoly.aeval _ _)

/-- 从可分投影本身取得全阶展开及其真实位置预算。 -/
theorem exists_projection_taylor_with_poles (b : PowerBasis F⟮X⟯ K) :
    ∃ τ : K →+* PowerSeries K, (∀ a, constantCoeff (τ a) = a) ∧
      τ (algebraMap F⟮X⟯ K RatFunc.X) = C (algebraMap F⟮X⟯ K RatFunc.X) + X ∧
      (∀ c : F, τ (algebraMap F⟮X⟯ K (RatFunc.C c)) = C (algebraMap F⟮X⟯ K (RatFunc.C c))) ∧
      ∀ a : K, LinearTaylorPoles F (τ a) := by
  obtain ⟨τ, hτ, hx, hc⟩ := exists_projection_taylor b (AlgHom.id F⟮X⟯ K)
  have h0 (a : K) : constantCoeff (τ a) = a := DFunLike.congr_fun hτ a
  exact ⟨τ, h0, hx, hc, linearTaylorPoles_projection F τ h0 hx hc⟩

end FormalDerivativeRiemann.GeneralFunctionField
