import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Resultant.Basic

import FormalDerivativeParity.Grading.PolynomialOmega
import FormalDerivativeParity.Problems.PolynomialQuadratic

/-!
# 一般次数的 Frobenius 符号链

本模块给出不依赖具体多项式分解的代数骨架。

1. 置换的符号等于 `(-1) ^ (d + 循环数)`；因此只要 `ω` 是 Frobenius 在根上的
   循环数，就有 `lambda = (-1) ^ d * sign(Frobenius)`。
2. Vandermonde 行列式在根的置换下按置换符号变换：`V (r ∘ σ) = sign σ * V r`。
3. 若 `V² = Δ`、`Δ` 基域中、且基域恰为 `σ` 的不动点域，则
   `sign σ = 1 ↔ Δ` 是基域中的平方。

把“不可约因子数 = Frobenius 循环数”和“判别式 = Vandermonde 平方”接入后，
即得到 `lambda(f) = (-1) ^ d * χ(disc f)`。这两项几何识别在本包中另行接入。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators

/-- 置换的循环数，包含不动点。 -/
noncomputable def numCycles {d : ℕ} (σ : Equiv.Perm (Fin d)) : ℕ :=
  σ.cycleType.card + Fintype.card (Function.fixedPoints σ)

/-- 置换符号等于 `(-1) ^ (d + 循环数)`。 -/
theorem sign_eq_neg_one_pow_numCycles {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (σ.sign : ℤ) = (-1 : ℤ) ^ (d + numCycles σ) := by
  rw [Equiv.Perm.sign_of_cycleType]
  rw [Units.val_pow_eq_pow_val]
  rw [show ((-1 : ℤˣ) : ℤ) = -1 by rfl]
  have he : d + numCycles σ =
      (σ.cycleType.sum + σ.cycleType.card) +
        2 * Fintype.card (Function.fixedPoints σ) := by
    unfold numCycles
    have hcard := Equiv.Perm.card_fixedPoints σ
    have hle := Equiv.Perm.sum_cycleType_le σ
    simp only [Fintype.card_fin] at hcard hle
    omega
  conv_rhs => rw [he, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- 若 `ω` 是 Frobenius 在根上的循环数，则
`lambda = (-1) ^ d * sign(Frobenius)`。 -/
theorem lambda_eq_neg_one_pow_mul_sign {d : ℕ} (σ : Equiv.Perm (Fin d)) (ω : ℕ)
    (hω : ω = numCycles σ) :
    ((-1 : ℤ) ^ ω) = (-1) ^ d * (σ.sign : ℤ) := by
  subst hω
  rw [sign_eq_neg_one_pow_numCycles σ, ← pow_add]
  conv_rhs =>
    rw [show d + (d + numCycles σ) = numCycles σ + 2 * d by omega, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one]

/-- 根的 Vandermonde 行列式。 -/
noncomputable def vandermonde {L : Type*} [CommRing L] {d : ℕ} (r : Fin d → L) : L :=
  (Matrix.vandermonde r).det

/-- 置换根的顺序，Vandermonde 行列式乘以置换符号。 -/
theorem vandermonde_comp_perm {L : Type*} [CommRing L] {d : ℕ}
    (r : Fin d → L) (σ : Equiv.Perm (Fin d)) :
    vandermonde (r ∘ σ) = (σ.sign : L) * vandermonde r := by
  unfold vandermonde
  rw [show Matrix.vandermonde (r ∘ σ) = (Matrix.vandermonde r).submatrix σ id by
    ext i j
    rfl]
  rw [Matrix.det_permute]

section SquareClass

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- 若 `V` 是 Vandermonde、`V ^ 2` 是基域中的 `Δ`，且基域恰为 `σ` 的不动点域，
则 `σ` 固定 `V` 当且仅当 `Δ` 是基域中的平方。 -/
theorem fixed_vandermonde_iff_isSquare
    (σ : L ≃ₐ[K] L) {V : L} (hV : V ≠ 0)
    (hfix : ∀ x : L, σ x = x ↔ ∃ y : K, algebraMap K L y = x)
    (Δ : K) (hΔ : algebraMap K L Δ = V ^ 2) :
    σ V = V ↔ IsSquare Δ := by
  constructor
  · intro hσV
    obtain ⟨c, hc⟩ := (hfix V).mp hσV
    refine ⟨c, ?_⟩
    apply (algebraMap K L).injective
    rw [map_mul, hc, hΔ]
    ring
  · rintro ⟨c, hc⟩
    have hV2 : V ^ 2 = (algebraMap K L c) ^ 2 := by
      rw [← hΔ, hc, map_mul, pow_two]
    have hVeq : V = algebraMap K L c ∨ V = -algebraMap K L c :=
      sq_eq_sq_iff_eq_or_eq_neg.mp hV2
    rcases hVeq with h | h
    · rw [h]
      exact σ.commutes c
    · rw [h, map_neg]
      exact congrArg Neg.neg (σ.commutes c)

/-- 若 `σ V = s V` 且 `s = ±1`，则 `s = 1` 当且仅当 `V` 被 `σ` 固定。 -/
theorem sign_eq_one_iff_fixed
    (σ : L ≃ₐ[K] L) {V : L} (hV : V ≠ 0) {s : ℤˣ}
    (h2 : (2 : L) ≠ 0) (hs : s = 1 ∨ s = -1)
    (hσV : σ V = (s : L) * V) :
    s = 1 ↔ σ V = V := by
  constructor
  · intro hs1
    rw [hσV, hs1]
    simp
  · intro hfixV
    have hmul : (s : L) * V = V := hσV ▸ hfixV
    have hsL : (s : L) = 1 := by
      have hmul' : (s : L) * V = 1 * V := by simpa [one_mul] using hmul
      exact mul_right_cancel₀ hV hmul'
    rcases hs with rfl | rfl
    · rfl
    · exfalso
      have hneg : (-1 : L) = 1 := by simpa using hsL
      have hzero : (2 : L) = 0 := by
        calc
          (2 : L) = 1 - (-1) := by ring
          _ = 0 := by rw [hneg]; ring
      exact h2 hzero

/-- Frobenius 符号为 `1` 当且仅当判别式是基域中的平方。 -/
theorem sign_eq_one_iff_isSquare_discriminant
    (σ : L ≃ₐ[K] L) {V : L} (hV : V ≠ 0) {s : ℤˣ}
    (h2 : (2 : L) ≠ 0) (hs : s = 1 ∨ s = -1)
    (hσV : σ V = (s : L) * V)
    (hfix : ∀ x : L, σ x = x ↔ ∃ y : K, algebraMap K L y = x)
    (Δ : K) (hΔ : algebraMap K L Δ = V ^ 2) :
    s = 1 ↔ IsSquare Δ := by
  rw [sign_eq_one_iff_fixed σ hV h2 hs hσV]
  exact fixed_vandermonde_iff_isSquare σ hV hfix Δ hΔ

end SquareClass

section RootAction

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq K]
variable {d : ℕ}

/-- 自同构作用在 Vandermonde 行列式上，等于按它诱导的根置换重排。
这是“判别式＝Vandermonde 平方”接入 Frobenius 的几何一步。 -/
theorem sigma_apply_vandermonde (σ : L ≃ₐ[K] L) (r : Fin d → L)
    (τ : Equiv.Perm (Fin d)) (hστ : ∀ i, σ (r i) = r (τ i)) :
    σ (vandermonde r) = vandermonde (r ∘ τ) := by
  unfold vandermonde
  rw [AlgEquiv.map_det]
  congr 1
  ext i j
  simp [Matrix.vandermonde, Function.comp, hστ]

/-- 自同构在 Vandermonde 行列式上的比例，恰好是它在根上的置换符号。 -/
theorem sigma_apply_vandermonde_eq_sign (σ : L ≃ₐ[K] L) (r : Fin d → L)
    (τ : Equiv.Perm (Fin d)) (hστ : ∀ i, σ (r i) = r (τ i)) :
    σ (vandermonde r) = (τ.sign : L) * vandermonde r := by
  rw [sigma_apply_vandermonde σ r τ hστ, vandermonde_comp_perm]

/-- 一般次数的判别式–Frobenius 符号识别：若 `Δ` 是 Vandermonde 的平方，
则根置换为偶当且仅当 `Δ` 在基域中是平方。 -/
theorem frobenius_sign_iff_isSquare_discriminant
    (σ : L ≃ₐ[K] L) (r : Fin d → L) (τ : Equiv.Perm (Fin d))
    (hστ : ∀ i, σ (r i) = r (τ i))
    (hV : vandermonde r ≠ 0) (h2 : (2 : L) ≠ 0)
    (hfix : ∀ x : L, σ x = x ↔ ∃ y : K, algebraMap K L y = x)
    (Δ : K) (hΔ : algebraMap K L Δ = vandermonde r ^ 2) :
    τ.sign = 1 ↔ IsSquare Δ :=
  sign_eq_one_iff_isSquare_discriminant σ hV h2 (Int.units_eq_one_or τ.sign)
    (sigma_apply_vandermonde_eq_sign σ r τ hστ) hfix Δ hΔ

/-- 把一般次数的链合成：若因子数等于 Frobenius 循环数，且 `Δ` 是 Vandermonde 的平方，
则 `λ(f) = (-1)^d χ(Δ)`。这里显式分离出“因子数＝循环数”这一待证输入。 -/
theorem lambda_eq_sign_mul_discrChar
    (σ : L ≃ₐ[K] L) (r : Fin d → L) (τ : Equiv.Perm (Fin d))
    (hστ : ∀ i, σ (r i) = r (τ i))
    (f : K[X]) (hΩ : omegaPoly f = numCycles τ)
    (hV : vandermonde r ≠ 0) (h2 : (2 : L) ≠ 0)
    (hfix : ∀ x : L, σ x = x ↔ ∃ y : K, algebraMap K L y = x)
    (Δ : K) (hΔ : algebraMap K L Δ = vandermonde r ^ 2) :
    lambdaPoly f = (-1 : ℤ) ^ d * discrChar Δ := by
  have hsign : τ.sign = 1 ↔ IsSquare Δ :=
    frobenius_sign_iff_isSquare_discriminant σ r τ hστ hV h2 hfix Δ hΔ
  have hlam : lambdaPoly f = (-1 : ℤ) ^ d * (τ.sign : ℤ) := by
    rw [lambdaPoly, hΩ]
    exact lambda_eq_neg_one_pow_mul_sign τ (numCycles τ) rfl
  rw [hlam]
  congr 1
  unfold discrChar
  by_cases hsq : IsSquare Δ
  · rw [if_pos hsq, hsign.mpr hsq]
    norm_num
  · have hne : τ.sign ≠ 1 := fun h => hsq (hsign.mp h)
    rcases Int.units_eq_one_or τ.sign with h | h
    · exact absurd h hne
    · rw [if_neg hsq, h]
      norm_num

end RootAction

section DerivativeProduct

variable {K : Type*} [Field K] [DecidableEq K]

/-- 因子数等于乘积的因子个数：`∏ (X - C (r i))` 的 `Ω` 就是因子个数。
这与根是否互异无关，因为 `Ω` 按重数计数。 -/
theorem omegaPoly_prod_X_sub_C_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (r : ι → K) :
    omegaPoly (∏ i ∈ s, (X - C (r i))) = s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have h1 : (X - C (r a)) ≠ 0 := (linearPoly_monic (r a)).ne_zero
      have h2 : (∏ i ∈ s, (X - C (r i))) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _
        exact (linearPoly_monic (r i)).ne_zero
      rw [Finset.prod_insert ha,
        omegaPoly_mul (a := X - C (r a)) (b := ∏ i ∈ s, (X - C (r i))) h1 h2, ih]
      rw [show (X - C (r a)) = linearPoly (r a) from rfl,
        omegaPoly_irreducible (linearPoly_irreducible (r a))]
      rw [Finset.card_insert_of_notMem ha]
      omega

/-- 全集的乘积版本。 -/
theorem omegaPoly_prod_X_sub_C {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → K) :
    omegaPoly (∏ i, (X - C (r i))) = Fintype.card ι := by
  classical
  simpa using omegaPoly_prod_X_sub_C_finset (Finset.univ) r

/-- 每个根处，首一乘积的导数等于其余根差之积。 -/
theorem eval_derivative_prod_X_sub_C {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → K) (j : ι) :
    (derivative (∏ i, (X - C (r i)))).eval (r j)
      = ∏ i ∈ Finset.univ.erase j, (r j - r i) := by
  classical
  rw [derivative_prod_finset, eval_finsetSum]
  simp only [derivative_X_sub_C, mul_one, eval_prod, eval_sub, eval_X, eval_C]
  refine Finset.sum_eq_single j ?_ ?_
  · intro b _ hb
    refine Finset.prod_eq_zero (f := fun x => r j - r x) (i := j) ?_ ?_
    · simp [Ne.symm hb]
    · simp
  · intro hj
    simp at hj

/-- 恒等置换的循环数等于点数。 -/
theorem numCycles_one (d : ℕ) : numCycles (1 : Equiv.Perm (Fin d)) = d := by
  unfold numCycles
  simp

/-- 分裂情形下的“因子数＝循环数”：若所有根都已落在基域内，则 `σ` 固定每个根，
诱导置换是恒等，因而 `Ω` 等于循环数。这给出缺口一在一个可证族上的精确闭合。 -/
theorem omegaPoly_eq_numCycles_of_split
    {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq K]
    {d : ℕ} (σ : L ≃ₐ[K] L) (r : Fin d → L) (τ : Equiv.Perm (Fin d))
    (s : Fin d → K) (hs : ∀ i, algebraMap K L (s i) = r i)
    (hστ : ∀ i, σ (r i) = r (τ i)) (hinj : Function.Injective r) :
    omegaPoly (∏ i, (X - C (s i))) = numCycles τ := by
  rw [omegaPoly_prod_X_sub_C, Fintype.card_fin]
  have hτ : τ = 1 := by
    refine Equiv.ext (fun i => ?_)
    show τ i = i
    have h : r (τ i) = r i := by
      rw [← hστ i, ← hs i]
      exact σ.commutes (s i)
    exact hinj h
  rw [hτ, numCycles_one]

end DerivativeProduct

section VandermondeIdentity

variable {K : Type*} [CommRing K]

/-- 非对角配对计数：`Fin d` 中严格递增数对的个数是 `d (d - 1) / 2`。 -/
theorem sum_card_Ioi_fin (d : ℕ) :
    (∑ i : Fin d, (Finset.Ioi i).card) = d * (d - 1) / 2 := by
  have hcard : ∀ i : Fin d, (Finset.Ioi i).card = d - 1 - (i : ℕ) := fun i => Fin.card_Ioi i
  simp_rw [hcard]
  rw [Fin.sum_univ_eq_sum_range (fun k => d - 1 - k)]
  rw [Finset.sum_range_reflect (fun k => k)]
  rw [Finset.sum_range_id]

/-- Vandermonde 重排：所有有序非对角差的乘积等于符号乘 Vandermonde 平方。 -/
theorem prod_erase_eq_sign_mul_vandermonde_sq {d : ℕ} (r : Fin d → K) :
    (∏ j, ∏ i ∈ Finset.univ.erase j, (r j - r i))
      = (-1 : K) ^ (d * (d - 1) / 2) * vandermonde r ^ 2 := by
  classical
  have hoff : (∏ i, ∏ j ∈ Finset.univ.erase i, (r i - r j))
      = ∏ i, ∏ j ∈ Finset.Ioi i, ((r i - r j) * (r j - r i)) := by
    have h := Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun a b : Fin d => r b - r a)
    simpa [Finset.erase_eq, Finset.compl_eq_univ_sdiff] using h.symm
  have hB : (∏ i, ∏ j ∈ Finset.Ioi i, (r j - r i)) = vandermonde r := by
    rw [vandermonde, Matrix.det_vandermonde]
  have hA : (∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j))
      = (-1 : K) ^ (d * (d - 1) / 2) * vandermonde r := by
    have hcongr : (∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j))
        = ∏ i, ∏ j ∈ Finset.Ioi i, (-(r j - r i)) := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      ring
    have hin : ∀ i : Fin d,
        (∏ j ∈ Finset.Ioi i, (-(r j - r i)))
          = (-1 : K) ^ (Finset.Ioi i).card * (∏ j ∈ Finset.Ioi i, (r j - r i)) := by
      intro i
      rw [show (∏ j ∈ Finset.Ioi i, (-(r j - r i)))
          = ∏ j ∈ Finset.Ioi i, ((-1 : K) * (r j - r i)) by
        apply Finset.prod_congr rfl
        intro j _
        ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hcongr]
    calc (∏ i, ∏ j ∈ Finset.Ioi i, (-(r j - r i)))
        = ∏ i, ((-1 : K) ^ (Finset.Ioi i).card *
            (∏ j ∈ Finset.Ioi i, (r j - r i))) := by
          apply Finset.prod_congr rfl
          intro i _
          exact hin i
      _ = (∏ i, (-1 : K) ^ (Finset.Ioi i).card) *
            (∏ i, ∏ j ∈ Finset.Ioi i, (r j - r i)) := by
          rw [Finset.prod_mul_distrib]
      _ = (-1 : K) ^ (∑ i, (Finset.Ioi i).card) *
            (∏ i, ∏ j ∈ Finset.Ioi i, (r j - r i)) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = (-1 : K) ^ (d * (d - 1) / 2) * vandermonde r := by
          rw [hB, sum_card_Ioi_fin]
  rw [hoff]
  simp_rw [Finset.prod_mul_distrib]
  rw [hA, hB]
  ring

end VandermondeIdentity

section PelletGeneral

variable {K : Type*} [Field K] [DecidableEq K]

/-- 根处导数之积等于符号乘 Vandermonde 平方。 -/
theorem prod_eval_derivative_eq_sign_mul_vandermonde_sq {d : ℕ} (r : Fin d → K) :
    (∏ j, (derivative (∏ i, (X - C (r i)))).eval (r j))
      = (-1 : K) ^ (d * (d - 1) / 2) * vandermonde r ^ 2 := by
  simp_rw [eval_derivative_prod_X_sub_C]
  exact prod_erase_eq_sign_mul_vandermonde_sq r

end PelletGeneral

section DiscrResultant

variable {K : Type*} [Field K]

/-- 首一多项式的判别式等于符号乘 `f` 与普通导数 `f′` 的结式：
`disc f = (-1) ^ (d (d - 1) / 2) Res(f, f′)`，其中 `d = f.natDegree`。
这是把判别式接入形式导数链条的算术入口。 -/
theorem discr_eq_neg_one_pow_mul_resultant {f : K[X]} (hmonic : f.Monic)
    (hf : 0 < f.degree) :
    Polynomial.discr f =
      (-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2) *
        Polynomial.resultant f f.derivative f.natDegree (f.natDegree - 1) := by
  have h := Polynomial.resultant_deriv (f := f) hf
  rw [hmonic.leadingCoeff, mul_one] at h
  have hs : (-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      (-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2) = 1 := by
    rw [← pow_add, show f.natDegree * (f.natDegree - 1) / 2 +
        f.natDegree * (f.natDegree - 1) / 2 =
        2 * (f.natDegree * (f.natDegree - 1) / 2) by ring, pow_mul, neg_one_sq,
      one_pow]
  rw [h, ← mul_assoc, hs, one_mul]

/-- 首一多项式分裂时，`f` 与 `f′` 的结式等于 `f′(α)` 在根上的乘积。 -/
theorem resultant_deriv_eq_prod_roots {f : K[X]} (hmonic : f.Monic) (hsplit : f.Splits) :
    Polynomial.resultant f f.derivative f.natDegree (f.natDegree - 1) =
      (f.roots.map f.derivative.eval).prod := by
  have h := Polynomial.resultant_eq_prod_eval f f.derivative (f.natDegree - 1)
    (Polynomial.natDegree_derivative_le f) hsplit
  rwa [hmonic.leadingCoeff, one_pow, one_mul] at h

/-- 首一分裂多项式的判别式等于 `(-1) ^ (d (d - 1) / 2)` 乘根处导数之积。
剩下的几何识别就是把该乘积写成 Vandermonde 的平方。 -/
theorem discr_eq_sign_mul_prod_derivative_roots {f : K[X]} (hmonic : f.Monic)
    (hdeg : 0 < f.degree) (hsplit : f.Splits) :
    Polynomial.discr f =
      (-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2) *
        (f.roots.map f.derivative.eval).prod := by
  rw [discr_eq_neg_one_pow_mul_resultant hmonic hdeg,
    resultant_deriv_eq_prod_roots hmonic hsplit]

end DiscrResultant

section PelletGeneralFinal

variable {K : Type*} [Field K] [DecidableEq K]

/-- 一般次数的“判别式＝Vandermonde 平方”：互异根 `r` 给出的首一乘积
`∏ (X - C (r i))` 满足 `disc = V(r) ^ 2`。 -/
theorem discr_prod_X_sub_C_eq_vandermonde_sq {d : ℕ} (hd : 0 < d) (r : Fin d → K)
    (hinj : Function.Injective r) :
    Polynomial.discr (∏ i, (X - C (r i))) = vandermonde r ^ 2 := by
  have hmonic : (∏ i, (X - C (r i))).Monic :=
    monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (r i))
  have hnat : (∏ i, (X - C (r i))).natDegree = d := by
    rw [natDegree_prod_of_monic Finset.univ (fun i => X - C (r i))
      (fun i _ => monic_X_sub_C (r i))]
    simp
  have hdeg : 0 < (∏ i, (X - C (r i))).degree := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hnat]
    exact_mod_cast hd
  have hsplit : (∏ i, (X - C (r i))).Splits :=
    Splits.prod (fun i _ => Splits.X_sub_C (r i))
  have hroots : ((∏ i, (X - C (r i))).roots.map
        (derivative (∏ i, (X - C (r i)))).eval).prod
      = ∏ j, (derivative (∏ i, (X - C (r i)))).eval (r j) := by
    have hfprod : (∏ i, (X - C (r i))) = (Finset.univ.image r).prod (fun a => X - C a) := by
      rw [Finset.prod_image (fun x _ y _ hxy => hinj hxy)]
    have hrootsval : (∏ i, (X - C (r i))).roots = (Finset.univ.image r).val := by
      rw [hfprod, roots_prod_X_sub_C]
    rw [hrootsval]
    rw [show ((Finset.univ.image r).val.map
          (derivative (∏ i, (X - C (r i)))).eval).prod
        = (Finset.univ.image r).prod (derivative (∏ i, (X - C (r i)))).eval from by
      simp [Finset.prod]]
    rw [Finset.prod_image (fun x _ y _ hxy => hinj hxy)]
  rw [discr_eq_sign_mul_prod_derivative_roots hmonic hdeg hsplit, hroots,
    prod_eval_derivative_eq_sign_mul_vandermonde_sq r, hnat]
  rw [← mul_assoc, ← pow_add,
    show d * (d - 1) / 2 + d * (d - 1) / 2 = 2 * (d * (d - 1) / 2) by ring,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- 一般次数的 Pellet 公式（完全分裂族）：互异根 `r` 给出的首一乘积满足
`λ(f) = (-1)^d χ(disc f)`。此处 `disc = V ^ 2` 自动是平方，故 `χ = 1`。 -/
theorem pellet_split {d : ℕ} (hd : 0 < d) (r : Fin d → K)
    (hinj : Function.Injective r) :
    lambdaPoly (∏ i, (X - C (r i)))
      = (-1 : ℤ) ^ d * discrChar (Polynomial.discr (∏ i, (X - C (r i)))) := by
  rw [discr_prod_X_sub_C_eq_vandermonde_sq hd r hinj]
  have hsq : IsSquare (vandermonde r ^ 2) := ⟨vandermonde r, pow_two _⟩
  rw [show discrChar (vandermonde r ^ 2) = 1 from by
    unfold discrChar
    rw [if_pos hsq]]
  rw [mul_one, lambdaPoly, omegaPoly_prod_X_sub_C, Fintype.card_fin]

end PelletGeneralFinal

end FormalDerivativeParity
