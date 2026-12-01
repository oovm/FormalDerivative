import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import FormalDerivative.Foundation.Factorization
import FormalDerivative.Instances.ArithmeticDerivative
import FormalDerivative.Relations.AdditiveDefect

/-!
# 共同微分接口：整数算术导数与函数域普通导数

两类算术共用同一个乘法微分框架：

* 任何加法导子 `D` 在单位上给出对数导数 `ℓ_D(u) = D u / u`，满足乘法加性与
  `D u = u · ℓ_D(u)`；
* 函数域侧：普通多项式求导是加法导子，缺陷为零；非零多项式的对数导数
  `∂P / P` 取值于分式域，并满足乘法加性；
* 整数侧：算术导数按定义就是 `D n = n · ℓ n`，但它在 `(1, 1)` 处有非零加法缺陷。

因此“都来自适当的 `ℓ`”是统一的，而加法相容性正是两边的实质差别。
-/

namespace FormalDerivative

open Polynomial

/-! ## 由导子构造对数导数 -/

/-- 单位上的对数导数 `D u / u`。 -/
noncomputable def derivationLog {A : Type*} [CommRing A] (D : A → A) (u : Aˣ) : A :=
  D (u : A) * ↑u⁻¹

/-- 单位对数导数满足乘法加性。 -/
theorem derivationLog_mul {A : Type*} [CommRing A] {D : A → A} (hD : IsDerivation D)
    (u v : Aˣ) :
    derivationLog D (u * v) = derivationLog D u + derivationLog D v := by
  unfold derivationLog
  rw [Units.val_mul, hD.map_mul]
  have hu : (↑u : A) * ↑(u⁻¹) = 1 := Units.mul_inv u
  have hv : (↑v : A) * ↑(v⁻¹) = 1 := Units.mul_inv v
  have huv : (↑((u * v)⁻¹) : A) = ↑(u⁻¹) * ↑(v⁻¹) := by
    rw [show (u * v)⁻¹ = u⁻¹ * v⁻¹ from mul_inv u v, Units.val_mul]
  rw [huv]
  calc (D (↑u) * ↑v + ↑u * D (↑v)) * (↑(u⁻¹) * ↑(v⁻¹))
      = D (↑u) * (↑v * ↑(v⁻¹)) * ↑(u⁻¹) +
          D (↑v) * (↑u * ↑(u⁻¹)) * ↑(v⁻¹) := by ring
    _ = D (↑u) * ↑(u⁻¹) + D (↑v) * ↑(v⁻¹) := by rw [hu, hv]; ring

/-- 对数导数重构原导数。 -/
theorem derivationLog_spec {A : Type*} [CommRing A] (D : A → A) (u : Aˣ) :
    (u : A) * derivationLog D u = D (u : A) := by
  unfold derivationLog
  calc (↑u : A) * (D (↑u) * ↑(u⁻¹)) = D (↑u) * ((↑u : A) * ↑(u⁻¹)) := by ring
    _ = D (↑u) := by rw [Units.mul_inv, mul_one]

/-! ## 多项式普通求导 -/

/-- 普通多项式求导是加法导子。 -/
theorem polynomialDerivative_isDerivation {K : Type*} [CommRing K] :
    IsDerivation (fun p : Polynomial K => p.derivative) where
  map_add := fun _ _ => Polynomial.derivative_add
  map_mul := fun _ _ => Polynomial.derivative_mul

/-- 普通多项式求导的加法缺陷恒为零。 -/
theorem polynomialDerivative_additiveDefect {K : Type*} [CommRing K]
    (p q : Polynomial K) :
    additiveDefect (fun r : Polynomial K => r.derivative) p q = 0 := by
  unfold additiveDefect
  change (p + q).derivative - p.derivative - q.derivative = 0
  rw [Polynomial.derivative_add]
  abel

/-! ## 多项式对数导数与分式域 -/

/-- 多项式对数导数 `∂P / P`，取值于分式域。 -/
noncomputable def polynomialLogDeriv {K : Type*} [Field K] (P : Polynomial K) :
    FractionRing (Polynomial K) :=
  (algebraMap (Polynomial K) (FractionRing (Polynomial K)) P)⁻¹ *
    algebraMap (Polynomial K) (FractionRing (Polynomial K)) P.derivative

/-- 非零多项式的对数导数在分式域中可乘。 -/
theorem polynomialLogDeriv_mul {K : Type*} [Field K] {P Q : Polynomial K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    polynomialLogDeriv (P * Q) = polynomialLogDeriv P + polynomialLogDeriv Q := by
  have hP' : algebraMap (Polynomial K) (FractionRing (Polynomial K)) P ≠ 0 := by
    intro h
    exact hP (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
      (by simpa using h))
  have hQ' : algebraMap (Polynomial K) (FractionRing (Polynomial K)) Q ≠ 0 := by
    intro h
    exact hQ (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
      (by simpa using h))
  unfold polynomialLogDeriv
  rw [map_mul, Polynomial.derivative_mul]
  field_simp
  rw [map_add, map_mul, map_mul]
  ring

/-- 对数导数重构普通导数：`∂P = P · (∂P / P)`。 -/
theorem polynomialLogDeriv_spec {K : Type*} [Field K] {P : Polynomial K} (hP : P ≠ 0) :
    algebraMap (Polynomial K) (FractionRing (Polynomial K)) P * polynomialLogDeriv P =
      algebraMap (Polynomial K) (FractionRing (Polynomial K)) P.derivative := by
  have hP' : algebraMap (Polynomial K) (FractionRing (Polynomial K)) P ≠ 0 := by
    intro h
    exact hP (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
      (by simpa using h))
  unfold polynomialLogDeriv
  rw [← mul_assoc, mul_inv_cancel₀ hP', one_mul]

/-- 首一不可约多项式的对数导数权重 `w_P = ∂P / P`。 -/
noncomputable def monicIrreducibleWeight {K : Type*} [Field K] (P : MonicIrreducible K) :
    FractionRing (Polynomial K) :=
  polynomialLogDeriv P.1

/-! ## 整数侧：对数导数与加法缺陷 -/

/-- 整数侧的乘法导数 `D n = n * ℓ n`，取值于 `ℚ`。 -/
noncomputable def arithmeticDerivativeRat (n : ℕ) : ℚ :=
  (n : ℚ) * reciprocalLogNat n

@[simp]
theorem arithmeticDerivativeRat_one : arithmeticDerivativeRat 1 = 0 := by
  simp [arithmeticDerivativeRat]

theorem arithmeticDerivativeRat_two : arithmeticDerivativeRat 2 = 1 := by
  have h : arithmeticDerivative (⟨2, by norm_num⟩ : NatPos) = 1 :=
    arithmeticDerivative_prime 2 Nat.prime_two
  unfold arithmeticDerivativeRat
  rw [show reciprocalLogNat 2 = reciprocalLog (⟨2, by norm_num⟩ : NatPos) from by
    simpa using reciprocalLogNat_apply (⟨2, by norm_num⟩ : NatPos)]
  simpa [arithmeticDerivative] using h

/-- 素数处标准算术导数取值为 `1`。 -/
theorem arithmeticDerivativeRat_prime {p : ℕ} (hp : p.Prime) :
    arithmeticDerivativeRat p = 1 := by
  have h : arithmeticDerivative (⟨p, hp.ne_zero⟩ : NatPos) = 1 :=
    arithmeticDerivative_prime p hp
  unfold arithmeticDerivativeRat
  rw [show reciprocalLogNat p = reciprocalLog (⟨p, hp.ne_zero⟩ : NatPos) from by
    simpa using reciprocalLogNat_apply (⟨p, hp.ne_zero⟩ : NatPos)]
  simpa [arithmeticDerivative] using h

/-- 整数侧算术导数在 `(1, 1)` 处有非零加法缺陷。 -/
theorem arithmeticDerivativeRat_defect_one_one :
    arithmeticDerivativeRat 2 - arithmeticDerivativeRat 1 - arithmeticDerivativeRat 1 = 1 := by
  rw [arithmeticDerivativeRat_two, arithmeticDerivativeRat_one]
  norm_num

/-! ## 加法关系 `a + b = c` 下的 Wronskian 消去

这是第二组跨对象问题（`A + B = C` 与微分消去）的代数核。对任意加法导子，
`W = a · D b - b · D a` 可以由 `c = a + b` 与 `D c` 重新表达；对一般映射，
恒等式额外带出加法缺陷项，正好记录整数侧与函数域侧的差别。
-/

/-- 含加法缺陷项的 Wronskian 消去恒等式。 -/
theorem wronskian_add_identity {A : Type*} [CommRing A] (D : A → A) (a b : A) :
    a * D b - b * D a =
      (a + b) * D b - b * D (a + b) + b * additiveDefect D a b := by
  unfold additiveDefect
  ring

/-- 导子情形：加法缺陷为零，Wronskian 由 `c = a + b` 消去。 -/
theorem wronskian_add_identity_of_derivation {A : Type*} [CommRing A] {D : A → A}
    (hD : IsDerivation D) (a b : A) :
    a * D b - b * D a = (a + b) * D b - b * D (a + b) := by
  rw [hD.map_add]
  ring

/-- 对称形式：Wronskian 也可写成 `a · D (a+b) - (a+b) · D a`。 -/
theorem wronskian_add_identity_of_derivation' {A : Type*} [CommRing A] {D : A → A}
    (hD : IsDerivation D) (a b : A) :
    a * D b - b * D a = a * D (a + b) - (a + b) * D a := by
  rw [hD.map_add]
  ring

/-- 含缺陷的对称形式。 -/
theorem wronskian_add_identity' {A : Type*} [CommRing A] (D : A → A) (a b : A) :
    a * D b - b * D a =
      a * D (a + b) - (a + b) * D a - a * additiveDefect D a b := by
  unfold additiveDefect
  ring

/-! ## 局部重数：导子降低重数至多一层

这是“局部重数到整体大小”层的第一条共同定理。对任意交换环上的导子，
若 `P ^ e` 整除 `f`，则 `P ^ (e - 1)` 整除 `D f`。证明只用 Leibniz 律与
幂法则，不需要特征、大小或赋值位置信息；多项式普通导数与权导子都可实例化。
-/

/-- 导子的幂法则：`D (a ^ (n + 1)) = (n + 1) * a ^ n * D a`。 -/
theorem IsDerivation.map_pow_succ {A : Type*} [CommRing A] {D : A → A}
    (hD : IsDerivation D) (a : A) (n : ℕ) :
    D (a ^ (n + 1)) = ((n + 1 : ℕ) : A) * a ^ n * D a := by
  induction n with
  | zero => simp [hD.map_one]
  | succ n ih =>
      rw [pow_succ, hD.map_mul, ih]
      rw [show a ^ (n + 1) = a ^ n * a by rw [pow_succ]]
      push_cast
      ring

/-- 局部重数上界：`P ^ e ∣ f → P ^ (e - 1) ∣ D f`。 -/
theorem pow_pred_dvd_derivation {A : Type*} [CommRing A] {D : A → A} (hD : IsDerivation D)
    {P : A} {e : ℕ} (he : 1 ≤ e) {f : A} (h : P ^ e ∣ f) :
    P ^ (e - 1) ∣ D f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  obtain ⟨g, rfl⟩ := h
  rw [Nat.succ_sub_one, hD.map_mul, hD.map_pow_succ]
  exact dvd_add
    (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left (P ^ k) ((k + 1 : ℕ) : A)) (D P)) g)
    (dvd_mul_of_dvd_left (pow_dvd_pow P (Nat.le_succ k)) (D g))

/-- 多项式普通导数的局部重数上界。 -/
theorem polynomial_pow_pred_dvd_derivative {K : Type*} [CommRing K]
    (P : Polynomial K) {e : ℕ} (he : 1 ≤ e) {f : Polynomial K} (h : P ^ e ∣ f) :
    P ^ (e - 1) ∣ f.derivative :=
  pow_pred_dvd_derivation polynomialDerivative_isDerivation he h

/-- 迭代局部重数上界：`P ^ e ∣ f → P ^ (e - m) ∣ D^[m] f`。 -/
theorem pow_sub_dvd_iterate_derivation {A : Type*} [CommRing A] {D : A → A}
    (hD : IsDerivation D) {P : A} {e m : ℕ} {f : A} (h : P ^ e ∣ f) :
    P ^ (e - m) ∣ Nat.iterate D m f := by
  induction m generalizing f e with
  | zero => simpa using h
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      by_cases hm : m < e
      · have he : 1 ≤ e - m := Nat.sub_pos_of_lt hm
        have hstep : P ^ (e - m - 1) ∣ D (Nat.iterate D m f) :=
          pow_pred_dvd_derivation hD he (ih h)
        rw [Nat.sub_succ]
        exact hstep
      · have hzero : e - (m + 1) = 0 := by
          apply Nat.sub_eq_zero_of_le
          exact Nat.le_trans (Nat.le_of_not_lt hm) (Nat.le_succ m)
        rw [hzero, pow_zero]
        exact one_dvd _

/-- 多项式普通导数的迭代局部重数上界。 -/
theorem polynomial_pow_sub_dvd_iterate_derivative {K : Type*} [CommRing K]
    (P : Polynomial K) {e m : ℕ} {f : Polynomial K} (h : P ^ e ∣ f) :
    P ^ (e - m) ∣ Nat.iterate (fun q : Polynomial K => q.derivative) m f :=
  pow_sub_dvd_iterate_derivation polynomialDerivative_isDerivation h

end FormalDerivative
