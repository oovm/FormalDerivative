import FormalDerivativeRiemann.JetSimpleRoot

/-!
# 有理函数的统一局部展开同余
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset PowerSeries
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {F K} {P : Place F K} {a b : ℤ} {x y : K} {m : ℕ}

open Filter

theorem cofinite_divisor_zero (D : Place F K →₀ ℤ) :
    ∀ᶠ P in cofinite, D P = 0 := by
  apply eventually_cofinite.mpr
  exact D.support.finite_toSet.subset fun P h => Finsupp.mem_support_iff.mpr h

variable (F) in
theorem cofinite_integral (a : K) :
    ∀ᶠ P in cofinite, orderAtLeast F K P 0 a := by
  filter_upwards [cofinite_divisor_zero (trueDivisorFinsupp F K a)] with P h
  exact Or.inr h.ge

theorem LinearTaylorPoles.cofinite_integral {u : PowerSeries K} (hu : LinearTaylorPoles F u) :
    ∀ᶠ P : Place F K in cofinite, JetIntegral P u := by
  obtain ⟨D, _, hd⟩ := hu
  filter_upwards [cofinite_divisor_zero D] with P hp
  intro n
  by_cases hz : coeff n u = 0
  · exact Or.inl hz
  have hn := (mem_trueRiemannRochSpace_iff F K hz).mp (hd n) P
  exact Or.inr (by simpa [Finsupp.smul_apply, hp] using hn)

variable {z : K} {u v : PowerSeries K}

theorem jetMatch_of_mul_right (huv : JetMatch P z m (u*v) (x*y))
    (hv : JetMatch P z m v y) (hu : JetIntegral P u) (hx : orderAtLeast F K P 0 x)
    (hz : orderAtLeast F K P 1 z) (hy : ¬ orderAtLeast F K P 1 y) :
    JetMatch P z m u x := by
  refine ⟨hu, hx, orderAtLeast.cancel_right ?_ hy⟩
  have h := ((hu.value hz m).mul hv.error).weaken (b := (m : ℤ)) (by simp)
  convert (huv.error.sub (jetValue_mul_order hu hv.series hz m)).sub h using 1
  ring

theorem orderAtLeast.pow_integral (h : orderAtLeast F K P 0 x) (n : ℕ) :
    orderAtLeast F K P 0 (x^n) := (h.pow n).weaken (by simp)

variable (τ : K →+* PowerSeries K)
    (h0 : ∀ a : K, constantCoeff (τ a) = a)
    (hx : τ (algebraMap F⟮X⟯ K RatFunc.X) = C (algebraMap F⟮X⟯ K RatFunc.X) + X)
    (hc : ∀ c : F, τ (algebraMap F⟮X⟯ K (RatFunc.C c)) =
      C (algebraMap F⟮X⟯ K (RatFunc.C c)))

include hx hc in
private theorem jetMatch_polynomial (p : F[X]) (φ : K →ₐ[F] K)
    (hm : 2 ≤ m) (hi : orderAtLeast F K P 0 (functionFieldX F K))
    (hz : orderAtLeast F K P 1 (φ (functionFieldX F K) - functionFieldX F K)) :
    JetMatch P (φ (functionFieldX F K) - functionFieldX F K) m
      (τ (algebraMap F⟮X⟯ K (algebraMap F[X] F⟮X⟯ p)))
      (φ (algebraMap F⟮X⟯ K (algebraMap F[X] F⟮X⟯ p))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a =>
    have hbase := jetMatch_shift hi hz hm
    rw [add_sub_cancel] at hbase
    have he : algebraMap F⟮X⟯ K (RatFunc.C a) = algebraMap F K a := by
      rw [IsScalarTower.algebraMap_apply F F⟮X⟯ K]
      rfl
    have ha : orderAtLeast F K P 0 (algebraMap F K a) := by
      by_cases h : a = 0
      · exact Or.inl (by rw [h, map_zero])
      exact Or.inr (by rw [trueDivisorFinsupp_const F K h]; simp)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, map_mul, map_pow, map_mul, map_pow, hc, hx, map_mul,
      map_pow, he, φ.commutes]
    exact (jetMatch_const ha _ (by omega : 0 < m)).mul (hbase.pow hz (by omega) n) hz

include h0 hx hc in
/-- 固定有理函数只产生一个有限坏集，适用于所有扩域层及截断阶。 -/
theorem cofinite_jetMatch_ratFunc (a : F⟮X⟯) :
    ∀ᶠ P in cofinite, ∀ r m : ℕ, 2 ≤ m →
      orderAtLeast F K P 1 ((functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K) →
      JetMatch P ((functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K) m
        (τ (algebraMap F⟮X⟯ K a)) ((algebraMap F⟮X⟯ K a)^(Fintype.card F ^ r)) := by
  let ι := algebraMap F[X] F⟮X⟯
  let j := algebraMap F⟮X⟯ K
  induction a using RatFunc.induction_on with
  | f p q hq =>
    have hne : ι q ≠ 0 := RatFunc.algebraMap_ne_zero hq
    have hn : j (ι q) ≠ 0 := (map_ne_zero_iff j j.injective).mpr hne
    let w := j (ι p / ι q)
    filter_upwards [cofinite_integral F (functionFieldX F K), cofinite_integral F w,
      cofinite_integral F (j (ι q))⁻¹,
      (linearTaylorPoles_projection F τ h0 hx hc w).cofinite_integral] with P hi hw hq' ht
    intro r m hm hz
    let φ := FiniteField.frobeniusAlgHom F K ^ r
    have hφ (a : K) : φ a = a^(Fintype.card F ^ r) := iterate_finiteFrobenius_apply F K r a
    have hpq (s : F[X]) : JetMatch P ((functionFieldX F K)^(Fintype.card F ^ r) -
        functionFieldX F K) m (τ (j (ι s))) ((j (ι s))^(Fintype.card F ^ r)) := by
      rw [← hφ, ← hφ]
      exact jetMatch_polynomial τ hx hc s φ hm hi (by rwa [hφ])
    refine jetMatch_of_mul_right ?prod (hpq q) ht (hw.pow_integral _) hz ?unit
    case unit =>
      apply not_positive_of_near_unit (pow_ne_zero (Fintype.card F ^ r) hn)
      · rw [← inv_pow]
        exact hq'.pow_integral _
      · exact Or.inl (sub_self _)
    case prod =>
      change JetMatch _ _ _ (τ (j (ι p / ι q)) * τ (j (ι q)))
        ((j (ι p / ι q))^_ * (j (ι q))^_)
      rw [← map_mul, ← mul_pow, ← map_mul, div_mul_cancel₀ _ hne]
      exact hpq p

end FormalDerivativeRiemann.GeneralFunctionField
