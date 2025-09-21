import FormalDerivative.Algebra.FunctionFieldDifferentDivisor
import FormalDerivative.Algebra.Differentiation
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# 单原素整数环的导数局部界（导子化路线第二块）

一般亏格 Mason–Stothers 的逐位置局部不等式（装配定理的 `hlocal`）依赖下面这条
核心估计：对有限位置 `P`、导子 `D = d/dX` 与分歧理想 `𝔇 = differentIdeal F[X] O_K`，

`ord_P(D y) ≥ ord_P(y) − 1 − v_P(𝔇)`。

本文件在整数环单原素（`O_K = F[X][θ]`）情形证明其中 `y ∈ O_K` 的版本：

`ord_P(D z) ≥ − v_P(𝔇)`（`z` 整时其阶非负，右端自动覆盖）。

证明路线（经典局部计算，不依赖 Riemann–Roch）：

1. **链式法则**：`D (aeval θ p) = aeval θ p' · D θ + coeffD p`，其中 `coeffD`
   把 `d/dX` 作用在系数（`F[X]`）上并在 `θ` 处求值；
2. **导子的显式值**：极小多项式 `m = minpoly F[X] θ` 给出
   `D θ = − coeffD m / aeval θ m'`（可分性保证 `aeval θ m' ≠ 0`）；
3. **分歧理想的显式生成元**：单原素 ⇒ `conductor = ⊤`，由
   `conductor_mul_differentIdeal` 得 `𝔇 = (aeval θ m')`，故
   `v_P(𝔇) = ord_P(aeval θ m')`（`differentExponent_eq_placeOrder_minpoly_deriv`）；
4. **合成**：`D (aeval θ p)` 的分子属于 `O_K`（阶非负），分母的阶恰为 `v_P(𝔇)`。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 400000

/-- 整数环到 `K` 的代数映射作为 `F[X]`-代数同态。 -/
noncomputable abbrev integersAlgHom : ringOfIntegers F K →ₐ[F[X]] K :=
  IsScalarTower.toAlgHom F[X] (ringOfIntegers F K) K

/-- 极小多项式导数值的跨环求值：`aeval (θ : K) p = (aeval θ p : K)`。 -/
theorem aeval_integers_cast (θ : ringOfIntegers F K) (p : (F[X])[X]) :
    Polynomial.aeval (θ : K) p = (Polynomial.aeval θ p : K) := by
  have h1 : (θ : K) = integersAlgHom F K θ := rfl
  rw [h1, Polynomial.aeval_algHom, AlgHom.comp_apply]
  rfl

/-! ## 导子的求和与幂法则 -/

/-- 加法导子把有限和送到和的导子。 -/
theorem IsDerivation.map_sum {A : Type*} [Ring A] (D : A → A) (hD : IsDerivation D)
    {ι : Type*} (s : Finset ι) (f : ι → A) : D (s.sum f) = s.sum fun i => D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, hD.map_zero]
  | insert i t hit ih =>
    rw [Finset.sum_insert hit, hD.map_add, Finset.sum_insert hit, ih]

/-- 导子在幂 `x ^ n` 上的值：`D (x ^ n) = (n : A) * x ^ (n − 1) * D x`。 -/
theorem IsDerivation.map_pow {A : Type*} [CommRing A] {D : A → A} (hD : IsDerivation D)
    (x : A) (n : ℕ) : D (x ^ n) = ((n : ℕ) : A) * x ^ (n - 1) * D x := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simpa using hD.map_one
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    rw [hD.map_pow_succ x m, Nat.succ_sub_one]

/-! ## 链式法则 -/

/-- **链式法则**：设 `D` 是交换环 `A` 的加法导子，且在 `F[X]` 的像上等于 `d/dX`。
则 `D (aeval θ p) = aeval θ p' · D θ + Σ i, (p.coeff i)' · θ ^ i`。
末项即“把 `d/dX` 作用在系数上的那部分贡献”。 -/
theorem isDerivation_aeval {A : Type*} [CommRing A] [Algebra F[X] A] (D : A → A)
    (hD : IsDerivation D) (θ : A)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] A x) = algebraMap F[X] A x.derivative)
    (p : (F[X])[X]) :
    D (Polynomial.aeval θ p) =
      Polynomial.aeval θ p.derivative * D θ +
        p.sum fun i a => algebraMap F[X] A a.derivative * θ ^ i := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rw [Polynomial.aeval_add, hD.map_add, ihp, ihq, Polynomial.derivative_add,
        Polynomial.aeval_add]
      have hsum : (p + q).sum (fun i a => algebraMap F[X] A (Polynomial.derivative a) * θ ^ i) =
          p.sum (fun i a => algebraMap F[X] A (Polynomial.derivative a) * θ ^ i) +
            q.sum (fun i a => algebraMap F[X] A (Polynomial.derivative a) * θ ^ i) :=
        Polynomial.sum_add_index p q _ (fun i => by simp) fun a b₁ b₂ => by
          rw [Polynomial.derivative_add, map_add, add_mul]
      rw [hsum]
      ring
  | monomial n a =>
      rw [Polynomial.aeval_monomial, hD.map_mul, hDmap, hD.map_pow,
        Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        Polynomial.sum_monomial_index a _ (by simp), mul_comm a, map_mul]
      simp only [map_nsmul, map_natCast, nsmul_eq_mul, mul_assoc]
      ring

/-! ## 推广链式法则：任意基环与系数导子 -/

/-- 导子的常数倍仍是导子：`fun x => c * D x`。 -/
theorem IsDerivation.const_mul {A : Type*} [CommRing A] (D : A → A) (hD : IsDerivation D)
    (c : A) : IsDerivation (fun x => c * D x) := by
  refine ⟨?_, ?_⟩
  · intro x y
    rw [hD.map_add]
    ring
  · intro x y
    rw [hD.map_mul]
    ring

/-- **推广链式法则**：设 `D` 是 `A` 的加法导子，`dR` 是基环 `R` 的加法导子，且
`D` 在 `R` 的像上等于 `dR`。则对 `θ : A` 与 `p : R[X]`：

`D (aeval θ p) = aeval θ p' · D θ + Σ i, aeval.. 把 dR 作用在系数上的贡献`。

与 `isDerivation_aeval` 同形，但基环 `R` 与系数导子 `dR` 都是任意的——
无穷远图 `F[X⁻¹]` 上 `d/dX = −X⁻²·d/dX⁻¹` 的系数导子不是标准求导，
必须走这条推广路线。 -/
theorem isDerivation_aeval_of_isDerivation {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (D : A → A) (hD : IsDerivation D) (dR : R → R) (hdR : IsDerivation dR)
    (θ : A) (hDmap : ∀ x : R, D (algebraMap R A x) = algebraMap R A (dR x)) (p : R[X]) :
    D (Polynomial.aeval θ p) =
      Polynomial.aeval θ p.derivative * D θ +
        p.sum fun i a => algebraMap R A (dR a) * θ ^ i := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rw [Polynomial.aeval_add, hD.map_add, ihp, ihq, Polynomial.derivative_add,
        Polynomial.aeval_add]
      have hsum : (p + q).sum (fun i a => algebraMap R A (dR a) * θ ^ i) =
          p.sum (fun i a => algebraMap R A (dR a) * θ ^ i) +
            q.sum (fun i a => algebraMap R A (dR a) * θ ^ i) :=
        Polynomial.sum_add_index p q _ (fun i => by simp [hdR.map_zero]) fun a b₁ b₂ => by
          rw [hdR.map_add, map_add, add_mul]
      rw [hsum]
      ring
  | monomial n a =>
      rw [Polynomial.aeval_monomial, hD.map_mul, hDmap, hD.map_pow,
        Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        Polynomial.sum_monomial_index a _ (by simp [hdR.map_zero]), mul_comm a, map_mul]
      simp only [map_nsmul, map_natCast, nsmul_eq_mul, mul_assoc]
      ring

/-! ## 单原素分歧理想 -/

/-- **单原素分歧理想**：`O_K = F[X][θ]` 且 `K = F(X)(θ)` 时
`differentIdeal F[X] O_K = (aeval θ (minpoly F[X] θ)')`。 -/
theorem differentIdeal_eq_span_minpoly_deriv (θ : ringOfIntegers F K)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤) :
    differentIdeal F[X] (ringOfIntegers F K) =
      Ideal.span {Polynomial.aeval θ (minpoly F[X] θ).derivative} := by
  have hf : conductor F[X] θ = ⊤ := conductor_eq_top_of_adjoin_eq_top hmon
  have h := conductor_mul_differentIdeal F[X] F⟮X⟯ K θ hmono
  rwa [hf, ← Ideal.one_eq_top, one_mul] at h

/-- 可分扩张中极小多项式导数值非零：`aeval θ (minpoly F[X] θ)' ≠ 0`。 -/
theorem aeval_minpoly_deriv_ne_zero (θ : ringOfIntegers F K) :
    Polynomial.aeval (θ : K) (minpoly F[X] θ).derivative ≠ 0 := by
  have hint : IsIntegral F[X] (θ : K) :=
    (IsIntegralClosure.isIntegral F[X] K θ).map (integersAlgHom F K)
  have hne : Polynomial.aeval (θ : K) (minpoly F⟮X⟯ (θ : K)).derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F⟮X⟯ (θ : K)).aeval_derivative_ne_zero
      (minpoly.aeval F⟮X⟯ (θ : K))
  have hmp : minpoly F⟮X⟯ (θ : K) =
      (minpoly F[X] (θ : K)).map (algebraMap F[X] F⟮X⟯) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F⟮X⟯ hint
  have hmp2 : minpoly F[X] (θ : K) = minpoly F[X] θ :=
    minpoly.algebraMap_eq (IsFractionRing.injective (ringOfIntegers F K) K) θ
  rw [hmp, hmp2, Polynomial.derivative_map] at hne
  rwa [Polynomial.aeval_map_algebraMap F⟮X⟯] at hne

/-- 单原素下分歧重数等于极小多项式导数值的阶。 -/
theorem differentExponent_eq_placeOrder_minpoly_deriv (θ : ringOfIntegers F K)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤) (P : FinitePlace F K) :
    (differentExponent F K P : ℤ) =
      placeOrder F K P (algebraMap (ringOfIntegers F K) K
        (Polynomial.aeval θ (minpoly F[X] θ).derivative)) := by
  set r : ringOfIntegers F K := Polynomial.aeval θ (minpoly F[X] θ).derivative with hr
  have hr0 : r ≠ 0 := by
    intro h0
    have h1 : Polynomial.aeval (θ : K) (minpoly F[X] θ).derivative = 0 := by
      rw [aeval_integers_cast]
      exact_mod_cast h0
    exact aeval_minpoly_deriv_ne_zero F K θ h1
  have hD : differentExponent F K P = multiplicity P.asIdeal (Ideal.span {r}) := by
    rw [differentExponent, differentIdeal_eq_span_minpoly_deriv F K θ hmon hmono, hr]
  have hpo : placeOrder F K P (algebraMap (ringOfIntegers F K) K r) =
      (multiplicity P.asIdeal (Ideal.span {r}) : ℤ) :=
    placeOrder_algebraMap_eq_multiplicity F K P hr0
  rw [hD]
  exact hpo.symm

/-! ## 核心局部界 -/

/-- **单原素导数局部界**：整数环元素在导子 `D` 作用下的阶不小于分歧重数的相反数：
`ord_P(D z) ≥ − v_P(𝔇)`。

证明：`z = p(θ)`，故 `D z = p'(θ)·Dθ + coeffD p = (coeffD p·m'(θ) − p'(θ)·coeffD m) / m'(θ)`；
分子整（阶非负），分母的阶恰为 `v_P(𝔇)`。 -/
theorem placeOrder_derivative_ge_neg_differentExponent
    (θ : ringOfIntegers F K)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (P : FinitePlace F K) (z : ringOfIntegers F K) :
    placeOrder F K P (D (z : K)) ≥ -(differentExponent F K P : ℤ) := by
  classical
  -- z = aeval θ p
  have hsurj : ∃ p : (F[X])[X], (z : K) = Polynomial.aeval (θ : K) p := by
    have hz : z ∈ (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) := by
      rw [hmon]
      simp
    rw [Algebra.adjoin_singleton_eq_range_aeval F[X] θ] at hz
    obtain ⟨p, hp⟩ := hz
    exact ⟨p, by rw [← hp, aeval_integers_cast]; rfl⟩
  obtain ⟨p, hp⟩ := hsurj
  rw [hp]
  set m : (F[X])[X] := minpoly F[X] θ with hm
  set dm : K := Polynomial.aeval (θ : K) m.derivative with hdm
  have hdmn : dm ≠ 0 := aeval_minpoly_deriv_ne_zero F K θ
  -- D θ = − coeffD m / dm
  have hDθ : D (θ : K) =
      -(m.sum fun i a => algebraMap F[X] K a.derivative * (θ : K) ^ i) * dm⁻¹ := by
    have hz0 : Polynomial.aeval (θ : K) m = 0 := by
      rw [aeval_integers_cast, hm, minpoly.aeval F[X] θ]
      rfl
    have h0 : D (Polynomial.aeval (θ : K) m) = 0 := by rw [hz0, hD.map_zero]
    have hc := isDerivation_aeval F D hD (θ : K) hDmap m
    rw [hc] at h0
    have h2 : dm * D (θ : K) +
        m.sum (fun i a => algebraMap F[X] K a.derivative * (θ : K) ^ i) = 0 := by
      convert h0 using 1
    rw [add_eq_zero_iff_eq_neg] at h2
    rw [← h2, mul_comm dm (D (θ : K)), mul_assoc, mul_inv_cancel₀ hdmn, mul_one]
  -- D (aeval (θ:K) p) = 分子 / dm
  have hDz : D (Polynomial.aeval (θ : K) p) =
      ((p.sum fun i a => algebraMap F[X] K a.derivative * (θ : K) ^ i) * dm -
        Polynomial.aeval (θ : K) p.derivative *
          (m.sum fun i a => algebraMap F[X] K a.derivative * (θ : K) ^ i)) * dm⁻¹ := by
    have hc := isDerivation_aeval F D hD (θ : K) hDmap p
    rw [hc, hDθ]
    field_simp [hdmn]
    ring
  -- 分子属于 O_K 的像
  have hint : ∃ w : ringOfIntegers F K,
      (w : K) = (p.sum fun i a => algebraMap F[X] K a.derivative * (θ : K) ^ i) * dm -
        Polynomial.aeval (θ : K) p.derivative *
          (m.sum fun i a => algebraMap F[X] K a.derivative * (θ : K) ^ i) := by
    refine ⟨(p.sum fun i a => algebraMap F[X] (ringOfIntegers F K) a.derivative * θ ^ i) *
        Polynomial.aeval θ m.derivative -
        Polynomial.aeval θ p.derivative *
          (m.sum fun i a => algebraMap F[X] (ringOfIntegers F K) a.derivative * θ ^ i), ?_⟩
    simp only [Polynomial.sum_def, dm]
    push_cast
    rw [aeval_integers_cast, aeval_integers_cast]
  obtain ⟨w, hw⟩ := hint
  rw [hDz, ← hw]
  by_cases hw0 : (w : K) = 0
  · rw [hw0, zero_mul, placeOrder_zero]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  · have hdeq : (differentExponent F K P : ℤ) = placeOrder F K P dm := by
      have h1 : dm = algebraMap (ringOfIntegers F K) K
          (Polynomial.aeval θ (minpoly F[X] θ).derivative) := by
        rw [hdm, aeval_integers_cast]
        rfl
      rw [h1, differentExponent_eq_placeOrder_minpoly_deriv F K θ hmon hmono]
    have hinv : placeOrder F K P (dm⁻¹) = -placeOrder F K P dm :=
      placeOrder_inv F K P dm
    have hwne : w ≠ 0 := fun h => hw0 (congrArg (algebraMap (ringOfIntegers F K) K) h)
    have hwge : (0 : ℤ) ≤ placeOrder F K P (w : K) := by
      convert Int.ofNat_nonneg _ using 1
      exact placeOrder_algebraMap_eq_multiplicity F K P hwne
    rw [placeOrder_mul F K P hw0 (inv_ne_zero hdmn), hinv, hdeq]
    linarith

end

end FormalDerivative
