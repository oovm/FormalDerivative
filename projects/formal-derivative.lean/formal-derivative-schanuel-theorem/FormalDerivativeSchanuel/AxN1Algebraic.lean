import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.RatFunc.AsPolynomial

import FormalDerivativeSchanuel.AxN1Rational
import FormalDerivativeSchanuel.RatFuncResidue
import FormalDerivativeSchanuel.ConstantField

/-!
# `n = 1` 主定理：配对 `Dx = Dy/y ≠ 0` 的 `x, y` 在常数域上代数独立

这是把"分别超越"推进到"彼此代数独立"的完整组装：

1. **系数逐项求导** `dcoeff`：把 B1 的 `ratFuncDerivation` 作用到多项式的每个系数；
2. **求导桥** `deriv_eval₂`：`D (eval₂ φ x p) = eval₂ φ x (dcoeff p) · Dy + eval₂ φ x p′ · Dx`，
   由 `RatFunc.induction_on'` 与 `Polynomial.induction_on'` 归纳；
3. **minpoly 计数**：若 `x` 在 `C(y)` 上代数，取 `f = minpoly`，对 `f(x) = 0` 求导并用
   `Dx = Dy/y` 消去 `Dy`，得 `g := dcoeff f + C(X⁻¹)·f′` 满足 `g(x) = 0` 且 `deg g < deg f`，
   由 `minpoly` 极小性 `g = 0`；取 `X^{deg f − 1}` 系数得
   `ratFuncDerivation (−f.coeff (n−1)) = (n : RatFunc C) · X⁻¹`，
   与 B3 的一元有理障碍矛盾（`n ≥ 1`，特征零）；
4. **二元粘合**：`MvPolynomial.finSuccEquiv` 把 `MvPolynomial (Fin 2) C` 拆成
   `(C[U])[X]`（`X` 对应 `x`，`U` 对应 `y`），系数经 `C[U] → RatFunc C` 送入
   `x_transcendental_over_Cy`，得 `AlgebraicIndependent C ![x, y]`。

这正是规划文档 §2 第 2–3 步在 `n = 1` 的无条件形式：不再假设 `LogFormsIndependent`。
-/

set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxN1Algebraic

open Polynomial
open FormalDerivative
open AxN1 AxN1Rational RatFuncDeriv RatFuncResidue

variable {K : Type*} [Field K] [CharZero K]
variable (D : K → K) (hD : IsDerivation D)

local notation "Ck" => constantSubfield D hD

/-- 系数逐项求导：`dcoeff (Σ aᵢ Xⁱ) = Σ (d/dX aᵢ) Xⁱ`。 -/
def dcoeff (p : (RatFunc Ck)[X]) : (RatFunc Ck)[X] :=
  p.sum fun n a => Polynomial.C (ratFuncDerivation a) * Polynomial.X ^ n

theorem dcoeff_add (p q : (RatFunc Ck)[X]) :
    dcoeff D hD (p + q) = dcoeff D hD p + dcoeff D hD q := by
  unfold dcoeff
  rw [Polynomial.sum_add_index]
  · intro i
    simp [map_zero]
  · intro a b₁ b₂
    rw [Derivation.map_add, Polynomial.C_add, add_mul]

theorem dcoeff_monomial (n : ℕ) (a : RatFunc Ck) :
    dcoeff D hD (Polynomial.monomial n a) =
      Polynomial.C (ratFuncDerivation a) * Polynomial.X ^ n := by
  unfold dcoeff
  rw [Polynomial.sum_monomial_index]
  · simp [map_zero]

theorem coeff_dcoeff (p : (RatFunc Ck)[X]) (n : ℕ) :
    (dcoeff D hD p).coeff n = ratFuncDerivation (p.coeff n) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rw [dcoeff_add, Polynomial.coeff_add, ihp, ihq,
        ← Derivation.map_add (ratFuncDerivation), Polynomial.coeff_add]
  | monomial k a =>
      rw [dcoeff_monomial, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
      by_cases hn : n = k
      · simp [hn]
      · simp [hn, map_zero]

/-- 求导桥：`D (eval₂ φ x p) = eval₂ φ x (dcoeff p) · Dy + eval₂ φ x p′ · Dx`。 -/
theorem deriv_eval₂ (x y : K) (ψ : RatFunc Ck →+* K)
    (hbridge : ∀ a : RatFunc Ck, D (ψ a) = ψ (ratFuncDerivation a) * D y)
    (p : (RatFunc Ck)[X]) :
    D (Polynomial.eval₂ ψ x p)
      = Polynomial.eval₂ ψ x (dcoeff D hD p) * D y
        + Polynomial.eval₂ ψ x (Polynomial.derivative p) * D x := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rw [Polynomial.eval₂_add, hD.map_add, dcoeff_add, Polynomial.derivative_add,
        Polynomial.eval₂_add, Polynomial.eval₂_add, ihp, ihq]
      ring
  | monomial n a =>
      rw [Polynomial.eval₂_monomial, dcoeff_monomial, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.derivative_monomial, Polynomial.eval₂_monomial]
      have h1 : D (ψ a * x ^ n) = ψ a • D (x ^ n) + x ^ n • D (ψ a) :=
        (derivInt D hD).leibniz (ψ a) (x ^ n)
      have h2 : D (x ^ n) = (n : K) * (x ^ (n - 1) * D x) := by
        have h := (derivInt D hD).leibniz_pow x n
        rw [nsmul_eq_mul, smul_eq_mul] at h
        exact h
      rw [h1, h2, hbridge]
      simp only [smul_eq_mul, map_mul, map_natCast]
      ring

/-- **`n = 1` 核心**：配对 `Dx = Dy/y ≠ 0` 下，`x` 在 `C(y)` 上超越。 -/
theorem x_transcendental_over_Cy (x y : K) (hy : Transcendental Ck y)
    (hpair : D x = D y / y) (hx : D x ≠ 0)
    (p : (RatFunc Ck)[X])
    (hp : Polynomial.eval₂ (phi D hD y hy).toRingHom x p = 0) : p = 0 := by
  classical
  by_contra hne
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, hD.map_zero, zero_div] at hpair
    exact hx hpair
  have hDy : D y = y * D x := by rw [hpair]; field_simp [hy0]
  have hDy0 : D y ≠ 0 := by rw [hDy]; exact mul_ne_zero hy0 hx
  let φ := phi D hD y hy
  letI : Algebra (RatFunc Ck) K := φ.toRingHom.toAlgebra
  have hp' : Polynomial.aeval x p = 0 := by
    rw [Polynomial.aeval_def]
    exact hp
  have h_alg : IsAlgebraic (RatFunc Ck) x := ⟨p, hne, hp'⟩
  let f := minpoly (RatFunc Ck) x
  have hf_mono : f.Monic := minpoly.monic h_alg.isIntegral
  have hf_ne : f ≠ 0 := minpoly.ne_zero h_alg.isIntegral
  have hf_root : Polynomial.aeval x f = 0 := minpoly.aeval _ x
  have hn : 0 < f.natDegree := minpoly.natDegree_pos h_alg.isIntegral
  have hbridge (a : RatFunc Ck) :
      D (algebraMap (RatFunc Ck) K a)
        = algebraMap (RatFunc Ck) K (ratFuncDerivation a) * D y := by
    change D (φ.toRingHom a) = φ.toRingHom (ratFuncDerivation a) * D y
    exact rational_bridge D hD y hy a
  have h0 : D (Polynomial.aeval x f)
      = Polynomial.aeval x (dcoeff D hD f) * D y
        + Polynomial.aeval x (Polynomial.derivative f) * D x := by
    have h := deriv_eval₂ D hD x y (algebraMap (RatFunc Ck) K) hbridge f
    simpa [Polynomial.aeval_def] using h
  rw [hf_root, hD.map_zero] at h0
  have hDx : D x = D y * y⁻¹ := by rw [hpair, div_eq_mul_inv]
  rw [hDx] at h0
  have hsum : Polynomial.aeval x (dcoeff D hD f)
      + y⁻¹ * Polynomial.aeval x (Polynomial.derivative f) = 0 := by
    have h2 : (Polynomial.aeval x (dcoeff D hD f) + y⁻¹ * Polynomial.aeval x (Polynomial.derivative f)) * D y = 0 := by
      rw [add_mul, h0]
      ring
    exact (mul_eq_zero.mp h2).resolve_right hDy0
  let g := dcoeff D hD f + Polynomial.C ((RatFunc.X (K := Ck))⁻¹) * Polynomial.derivative f
  have phiXinv : φ ((RatFunc.X (K := Ck))⁻¹) = y⁻¹ := by
    rw [map_inv₀, phi_X D hD y hy]
  have hgx : Polynomial.aeval x g = 0 := by
    rw [map_add, map_mul, Polynomial.aeval_C]
    rw [show algebraMap (RatFunc Ck) K ((RatFunc.X (K := Ck))⁻¹) = φ ((RatFunc.X (K := Ck))⁻¹) from rfl]
    rw [phiXinv]
    exact hsum
  have h1 : (dcoeff D hD f).natDegree ≤ f.natDegree - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [coeff_dcoeff]
    have hle : f.natDegree ≤ m := by omega
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rw [Polynomial.coeff_natDegree, hf_mono.leadingCoeff,
        Derivation.map_one_eq_zero (ratFuncDerivation)]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]
  have h2 : (Polynomial.C ((RatFunc.X (K := Ck))⁻¹) * Polynomial.derivative f).natDegree
      ≤ f.natDegree - 1 := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero RatFunc.X_ne_zero)]
    exact Polynomial.natDegree_derivative_le f
  have hgd : g.natDegree < f.natDegree := by
    have h4 : g.natDegree ≤ max (dcoeff D hD f).natDegree
        (Polynomial.C ((RatFunc.X (K := Ck))⁻¹) * Polynomial.derivative f).natDegree :=
      Polynomial.natDegree_add_le _ _
    have h5 : max (dcoeff D hD f).natDegree
        (Polynomial.C ((RatFunc.X (K := Ck))⁻¹) * Polynomial.derivative f).natDegree
        ≤ f.natDegree - 1 := Nat.max_le.mpr ⟨h1, h2⟩
    omega
  have hg0 : g = 0 := by
    by_contra hgn
    have hdvd : f ∣ g := minpoly.dvd (RatFunc Ck) x hgx
    have := Monic.natDegree_le_of_dvd hf_mono hgn hdvd
    omega
  have hgn : ratFuncDerivation (f.coeff (f.natDegree - 1))
      + (RatFunc.X (K := Ck))⁻¹ * (f.natDegree : RatFunc Ck) = 0 := by
    have hco : g.coeff (f.natDegree - 1) = 0 := by
      rw [hg0, Polynomial.coeff_zero]
    rw [show g = _ from rfl, Polynomial.coeff_add, coeff_dcoeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_derivative] at hco
    have hcast : ↑(f.natDegree - 1) + (1 : RatFunc Ck) = (f.natDegree : RatFunc Ck) := by
      exact_mod_cast show (f.natDegree - 1) + 1 = f.natDegree by omega
    rw [show f.natDegree - 1 + 1 = f.natDegree by omega, hcast,
      Polynomial.coeff_natDegree, hf_mono.leadingCoeff, one_mul] at hco
    exact hco
  have hmc : (f.natDegree : Ck) ≠ 0 := by
    intro h
    have h2 : (f.natDegree : K) = 0 := by simpa using h
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn) h2
  haveI : CharZero Ck :=
    ⟨fun a b h => Nat.cast_injective (congrArg Subtype.val h)⟩
  let R : RatFunc Ck := -(f.coeff (f.natDegree - 1))
  have hR : ratFuncDerivation R
      = RatFunc.C (f.natDegree : Ck) * (RatFunc.X (K := Ck))⁻¹ := by
    unfold R
    rw [map_neg]
    apply neg_eq_iff_add_eq_zero.mpr
    rw [mul_comm, map_natCast]
    exact hgn
  exact no_ratFunc_antiderivative_recip (K := Ck) (f.natDegree : Ck) hmc ⟨R, hR⟩

/-- **`n = 1` 主定理**：配对 `Dx = Dy/y ≠ 0` 的 `x, y` 在常数域 `C = ker D` 上代数独立。 -/
theorem algebraicIndependent_pair {x y : K} (hy : y ≠ 0) (hpair : D x = D y / y) (hx : D x ≠ 0) :
    AlgebraicIndependent Ck ![x, y] := by
  obtain ⟨_, hyT⟩ := transcendental_of_pair hD hy hpair hx
  let φ := phi D hD y hyT
  have htrans : ∀ q : (RatFunc Ck)[X],
      Polynomial.eval₂ φ.toRingHom x q = 0 → q = 0 :=
    x_transcendental_over_Cy D hD x y hyT hpair hx
  have phiX : φ (RatFunc.X (K := Ck)) = y := phi_X D hD y hyT
  rw [algebraicIndependent_iff]
  intro p hp
  let F := MvPolynomial.finSuccEquiv Ck 1
  let g : MvPolynomial (Fin 1) Ck →ₐ[Ck] RatFunc Ck :=
    MvPolynomial.aeval ![RatFunc.X (K := Ck)]
  let ψ' : MvPolynomial (Fin 1) Ck →+* K :=
    ((MvPolynomial.aeval ![y] : MvPolynomial (Fin 1) Ck →ₐ[Ck] K) :
      MvPolynomial (Fin 1) Ck →+* K)
  have hψ : φ.toRingHom.comp g.toRingHom = ψ' := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      rw [RingHom.comp_apply]
      simp [g, ψ']
      rw [← RatFunc.algebraMap_eq_C, AlgHom.map_algebraMap]
    · intro i
      fin_cases i
      rw [RingHom.comp_apply]
      simp [g, ψ', phiX]
  have hgen : (Polynomial.eval₂RingHom ψ' x).comp F.toRingHom
      = (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) Ck →ₐ[Ck] K) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      rw [RingHom.comp_apply]
      have hF : F.toRingEquiv.toRingHom (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
        show F (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r)
        rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
        rfl
      rw [hF]
      simp [ψ']
    · intro i
      have hi : i = 0 ∨ i = 1 := by
        fin_cases i <;> simp
      rcases hi with rfl | rfl
      · rw [RingHom.comp_apply]
        have hx0 : F.toRingEquiv.toRingHom (MvPolynomial.X 0) = Polynomial.X :=
          MvPolynomial.finSuccEquiv_X_zero (R := Ck) (n := 1)
        rw [hx0]
        simp [MvPolynomial.aeval_X]
      · rw [RingHom.comp_apply]
        have hx1 : F.toRingEquiv.toRingHom (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) :=
          MvPolynomial.finSuccEquiv_X_succ (R := Ck) (n := 1) (j := (0 : Fin 1))
        rw [hx1]
        simp [ψ']
  have hkey : Polynomial.eval₂ φ.toRingHom x ((F p).map g.toRingHom)
      = MvPolynomial.aeval ![x, y] p := by
    rw [Polynomial.eval₂_map, hψ]
    exact DFunLike.congr_fun hgen p
  have hq0 := htrans ((F p).map g.toRingHom) (by rw [hkey]; exact hp)
  have hinj : Function.Injective g.toRingHom := by
    have h1 : Function.Injective
        (MvPolynomial.aeval ![RatFunc.X (K := Ck)] :
          MvPolynomial (Fin 1) Ck →ₐ[Ck] RatFunc Ck) := by
      rw [← algebraicIndependent_iff_injective_aeval, algebraicIndependent_iff_transcendental]
      exact RatFunc.transcendental_X
    simpa [g] using h1
  have hF0 : F p = 0 := (Polynomial.map_eq_zero_iff hinj).mp hq0
  exact F.injective hF0

end AxN1Algebraic

end FormalDerivativeSchanuel
