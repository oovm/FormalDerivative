import FormalDerivativeRiemann.FunctionFieldZetaEulerGeneral
import FormalDerivativeElementary.FunctionField.RiemannInequalityUnconditional
import FormalDerivative.Algebra.FunctionFieldTwoChartH1
import Mathlib.FieldTheory.RatFunc.IntermediateField

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 完整常数域条件

一般位置 Euler 乘积可以对任意有限可分扩张 `K/F(X)` 定义，但把它解释为
“几何连通的光滑射影曲线”的 ζ 函数时，需要 `F` 是 `K` 的完整常数域。
等价的常用代数条件是：`K` 中每个在 `F` 上代数的元素都来自 `F`。

对有限域 `F`，这也排除了 `K` 实际以更大有限域为常数域、从而使底域
`q^r+1` 与 Frobenius 幂和解释发生周期错位的情形。本文件只固定这一范围
条件并验证有理函数域，不把它误当成已经证明的几何连通性定理。
-/

namespace FormalDerivativeRiemann
namespace GeneralFunctionField

open FunctionField FormalDerivative
open scoped Polynomial RatFunc

variable (F K : Type*) [Field F] [Field K] [Algebra F K]

/-- `F` 在 `K` 中代数封闭：`K` 的每个 `F`-代数元都属于 `algebraMap F K` 的像。 -/
def FullConstantField : Prop :=
  ∀ x : K, IsAlgebraic F x → ∃ c : F, algebraMap F K c = x

theorem fullConstantField_iff_isIntegral :
    FullConstantField F K ↔
      ∀ x : K, IsIntegral F x → ∃ c : F, algebraMap F K c = x := by
  constructor
  · intro h x hx
    exact h x hx.isAlgebraic
  · intro h x hx
    exact h x (isAlgebraic_iff_isIntegral.mp hx)

/-- 有理函数域的常数域恰为 `F`。 -/
theorem fullConstantField_ratFunc (F : Type*) [Field F] :
    FullConstantField F (RatFunc F) := by
  intro x hx
  by_contra h
  push_neg at h
  have hne : ¬∃ c : F, x = RatFunc.C c := by
    rintro ⟨c, rfl⟩
    exact h c (by rw [RatFunc.algebraMap_eq_C])
  have htr : Transcendental F x := RatFunc.transcendental_of_ne_C x hne
  exact htr hx

section TwoChart

variable [Fintype F] [DecidableEq F]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [IsScalarTower F F⟮X⟯ K]

/-- 两图整数环中的元素属于完整位置的 `L(0)`。 -/
theorem mem_riemannRochSpace_zero_of_mem_twoChartB0
    {z : K} (h0 : z ∈ twoChartB0 F K)
    (hinf : z ∈ twoChartBInf F K) :
    z ∈ riemannRochSpace F K 0 := by
  by_cases hz : z = 0
  · exact Or.inl hz
  · apply (mem_riemannRochSpace_iff F K hz).mpr
    rcases (IsIntegralClosure.isIntegral_iff
      (A := ringOfIntegers F K) (R := F[X]) (B := K)).mp
      ((mem_twoChartB0 F K).mp h0) with ⟨a, ha⟩
    rcases (IsIntegralClosure.isIntegral_iff
      (A := InfinityIntegers F K) (R := infinityPolynomials F K) (B := K)).mp
      ((mem_twoChartBInf F K).mp hinf) with ⟨b, hb⟩
    intro P
    rcases P with P | P
    · change 0 ≤ 0 + placeOrder F K P z
      have ha0 : a ≠ 0 := by
        intro hzero
        apply hz
        rw [← ha, hzero, map_zero]
      rw [← ha, placeOrder_algebraMap_eq_multiplicity F K P ha0]
      exact Nat.cast_nonneg _
    · change 0 ≤ 0 + infinityOrder F K P z
      have hb0 : b ≠ 0 := by
        intro hzero
        apply hz
        rw [← hb, hzero, map_zero]
      rw [← hb, infinityOrder_algebraMap_eq_multiplicity F K P hb0]
      exact Nat.cast_nonneg _

/-- **完整常数域下，两图 `H0` 的每个元素都是底域常数。**

证明不假设 `H0` 自身有限维：`z` 的所有幂都在有限维空间 `L(0)` 中，
故幂序列线性相关并给出非零多项式关系。 -/
theorem eq_algebraMap_F_of_mem_twoChartH0
    (hfull : FullConstantField F K) {z : K} (hz : z ∈ twoChartH0 F K) :
    ∃ c : F, algebraMap F K c = z := by
  classical
  obtain ⟨hz0, hzinf⟩ := Submodule.mem_inf.mp hz
  have hpow : ∀ n : ℕ, z ^ n ∈ riemannRochSpace F K 0 := by
    intro n
    apply mem_riemannRochSpace_zero_of_mem_twoChartB0 F K
    · exact Subalgebra.pow_mem (twoChartB0 F K) hz0 n
    · exact Subalgebra.pow_mem (twoChartBInf F K) hzinf n
  let V := riemannRochSpace F K 0
  haveI : FiniteDimensional F V := finiteDimensional_riemannRochSpace_zero F K
  let N := Module.finrank F V + 1
  let v : Fin N → V := fun i => ⟨z ^ (i : ℕ), hpow _⟩
  have hdep : ¬ LinearIndependent F v := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    dsimp [N] at hcard
    omega
  obtain ⟨g, hsum, i, hgi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let p : Polynomial F := ∑ i : Fin N, Polynomial.C (g i) * Polynomial.X ^ (i : ℕ)
  have hcoeff_sum : ∀ s : Finset (Fin N),
      (∑ j ∈ s, Polynomial.C (g j) * Polynomial.X ^ (j : ℕ)).coeff (i : ℕ) =
        ∑ j ∈ s, (Polynomial.C (g j) * Polynomial.X ^ (j : ℕ)).coeff (i : ℕ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        simp [ih]
  have hp0 : p ≠ 0 := by
    intro hp
    have hcoeff := congrArg (fun q : Polynomial F => q.coeff (i : ℕ)) hp
    have hi : (i : ℕ) < N := i.isLt
    dsimp [p] at hcoeff
    rw [hcoeff_sum Finset.univ] at hcoeff
    have hsingle : (∑ j : Fin N,
        (Polynomial.C (g j) * Polynomial.X ^ (j : ℕ)).coeff (i : ℕ)) = g i := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [Polynomial.coeff_C_mul_X_pow]
      · intro j _ hji
        have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
        have hne' : (i : ℕ) ≠ (j : ℕ) := Ne.symm hne
        simp [Polynomial.coeff_C_mul_X_pow, hne']
    rw [hsingle] at hcoeff
    exact hgi hcoeff
  apply hfull z
  refine ⟨p, hp0, ?_⟩
  have haeval : Polynomial.aeval z p = ∑ i : Fin N, g i • (z ^ (i : ℕ)) := by
    simp only [p, map_sum, Polynomial.aeval_mul, Polynomial.aeval_C,
      Polynomial.aeval_X_pow, Algebra.smul_def]
  rw [haeval]
  have hsumK : ∑ i : Fin N, g i • (z ^ (i : ℕ)) = 0 := by
    have h := congrArg (Submodule.subtype V) hsum
    rw [map_sum (Submodule.subtype V)] at h
    exact h
  exact hsumK

/-- 完整常数域下 `H0 = F · 1`。 -/
theorem twoChartH0_eq_span_one_of_fullConstantField
    (hfull : FullConstantField F K) :
    twoChartH0 F K = Submodule.span F {(1 : K)} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨c, hc⟩ := eq_algebraMap_F_of_mem_twoChartH0 F K hfull hz
    rw [← hc]
    have hsmul : algebraMap F K c = c • (1 : K) := by
      simp [Algebra.smul_def]
    rw [hsmul]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton 1))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_inf.mpr ⟨(twoChartB0 F K).one_mem, (twoChartBInf F K).one_mem⟩

/-- 两图 `H0` 包含于完整位置的 `L(0)`。 -/
theorem twoChartH0_le_riemannRochSpace_zero :
    twoChartH0 F K ≤ riemannRochSpace F K 0 := by
  intro z hz
  obtain ⟨hz0, hzinf⟩ := Submodule.mem_inf.mp hz
  exact mem_riemannRochSpace_zero_of_mem_twoChartB0 F K hz0 hzinf

/-- 完整常数域下 `finrank H0 = 1`，可直接接入算术 genus 与 `H1` 的等式。 -/
theorem twoChartH0_finrank_of_fullConstantField
    (hfull : FullConstantField F K) : Module.finrank F (twoChartH0 F K) = 1 := by
  rw [twoChartH0_eq_span_one_of_fullConstantField F K hfull]
  exact finrank_span_singleton (K := F) (V := K) one_ne_zero

/-- 完整常数域下 `L(0)` 的维数也为 `1`。

`H0 ≤ L(0)` 给出有限维性，而 `L(0)` 的每个元素在所有位置非负，
特别属于两图整数环，故反向包含成立。 -/
theorem riemannRochSpace_zero_eq_twoChartH0_of_fullConstantField
    (hfull : FullConstantField F K) :
    riemannRochSpace F K 0 = twoChartH0 F K := by
  apply le_antisymm ?_ (twoChartH0_le_riemannRochSpace_zero F K)
  intro z hz
  by_cases hz0 : z = 0
  · subst z; exact (twoChartH0 F K).zero_mem
  · have hall := (mem_riemannRochSpace_iff F K hz0).mp hz
    have hfinite : ∀ P : FinitePlace F K, 0 ≤ placeOrder F K P z := by
      intro P
      have h := hall (Sum.inl P)
      rw [placeOrderFull_inl] at h
      simpa using h
    have hinf : ∀ Q : InfinityPlace F K, 0 ≤ infinityOrder F K Q z := by
      intro Q
      have h := hall (Sum.inr Q)
      rw [placeOrderFull_inr] at h
      simpa using h
    have hzB0 : z ∈ twoChartB0 F K := by
      rw [mem_twoChartB0]
      exact isIntegral_of_forall_placeOrder_nonneg F K hfinite
    have hzBInf : z ∈ twoChartBInf F K := by
      rw [mem_twoChartBInf]
      exact IsIntegralClosure.isIntegral_iff.mpr
        (IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K z
          (fun Q => (infinityOrder_nonneg_iff_valuation_le_one F K Q hz0).mp (hinf Q)))
    exact Submodule.mem_inf.mpr ⟨hzB0, hzBInf⟩

/-- 完整常数域下 Riemann 不等式的 `L(0)` 常数条件自动成立。 -/
theorem riemannRochSpace_zero_finrank_of_fullConstantField
    (hfull : FullConstantField F K) :
    Module.finrank F ↥(riemannRochSpace F K 0) = 1 := by
  rw [riemannRochSpace_zero_eq_twoChartH0_of_fullConstantField F K hfull]
  exact twoChartH0_finrank_of_fullConstantField F K hfull

/-- 完整常数域下的无条件 Riemann 不等式。 -/
theorem riemannInequality_of_fullConstantField
    (hfull : FullConstantField F K) (D : Place F K →₀ ℤ)
    (hD : ∀ P, 0 ≤ D P)
    (hred : ∀ P, truePlaceDegree F K P = 0 → D P ≤ 0) :
    Module.finrank F ↥(riemannRochSpace F K D) ≤
      (trueDegreeOf F K D).toNat + 1 :=
  riemannInequality_unconditional F K
    (riemannRochSpace_zero_finrank_of_fullConstantField F K hfull) D hD hred

/-- 完整常数域下，两图算术 genus 等于 `H¹` 的维数。 -/
theorem twoChartArithmeticGenus_eq_finrank_H1_of_fullConstantField
    (hfull : FullConstantField F K) :
    twoChartArithmeticGenus F K = (Module.finrank F (twoChartH1 F K) : ℤ) :=
  twoChartArithmeticGenus_eq_finrank_H1 F K
    (twoChartH0_finrank_of_fullConstantField F K hfull)

end TwoChart

end GeneralFunctionField
end FormalDerivativeRiemann
