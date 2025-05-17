import FormalDerivativeSchanuel.SixExponentials.SixExpAlgebra
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# 六指数定理：清分母矩阵元 `γ_{m,n}`

第二十五个逻辑块：设 `β_{ij}` 是 `A·exp(x_i y_j)` 在数域 `E` 中的代数整数，
对指数向量 `mf m : Fin 2 → ℕ`、`nf n : Fin 3 → ℕ` 定义

`γ_{m,n} = A^{E0 - s(m,n)} ∏ β_{ij}^{mf_i nf_j}`，

其中 `s(m,n) = ∑_{i,j} mf_i nf_j`。证明：

* `γ_{m,n}` 是代数整数；
* 在嵌入 `ι` 下 `ι(γ_{m,n}) = A^{E0} · exp(λ_m t_n)`。
-/

open Finset

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 带整数缩放因子的单项式乘积映射。 -/
theorem map_prod_pow_exp_scaled {E : Type*} [CommRing E] (ι : E →+* ℂ) (A : ℕ)
    (x : Fin 2 → ℝ) (y : Fin 3 → ℝ) (β : Fin 2 → Fin 3 → E)
    (hβ : ∀ i j, ι (β i j) = (A : ℂ) * ((Real.exp (x i * y j) : ℝ) : ℂ))
    (m : Fin 2 → ℕ) (n : Fin 3 → ℕ) :
    ι (∏ i : Fin 2, ∏ j : Fin 3, β i j ^ (m i * n j)) =
      (A : ℂ) ^ (∑ i : Fin 2, ∑ j : Fin 3, m i * n j) *
        ((Real.exp ((∑ i : Fin 2, (m i : ℝ) * x i) *
          (∑ j : Fin 3, (n j : ℝ) * y j)) : ℝ) : ℂ) := by
  rw [map_prod]
  simp only [map_prod, map_pow, hβ, mul_pow]
  simp_rw [Finset.prod_mul_distrib]
  rw [← complex_exp_freq_mul_node]
  congr 1
  have hinner : ∀ i : Fin 2, (∏ j : Fin 3, (A : ℂ) ^ (m i * n j)) =
      (A : ℂ) ^ (∑ j : Fin 3, m i * n j) := fun i =>
    Finset.prod_pow_eq_pow_sum (s := Finset.univ) (f := fun j : Fin 3 => m i * n j)
      (a := (A : ℂ))
  simp_rw [hinner]
  rw [Finset.prod_pow_eq_pow_sum (s := Finset.univ)
    (f := fun i : Fin 2 => ∑ j : Fin 3, m i * n j) (a := (A : ℂ))]

/-- 清分母矩阵元 `γ_{m,n}`。 -/
noncomputable def gammaEntry {E : Type*} [CommRing E] {N : ℕ} (A E0 : ℕ)
    (β : Fin 2 → Fin 3 → E) (mf : Fin N → Fin 2 → ℕ) (nf : Fin N → Fin 3 → ℕ)
    (m n : Fin N) : E :=
  (A : E) ^ (E0 - ∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j) *
    ∏ i : Fin 2, ∏ j : Fin 3, β i j ^ (mf m i * nf n j)

/-- `γ_{m,n}` 是代数整数。 -/
theorem isIntegral_gammaEntry {E : Type*} [CommRing E] {N : ℕ} (A E0 : ℕ)
    (β : Fin 2 → Fin 3 → E) (hb : ∀ i j, IsIntegral ℤ (β i j))
    (mf : Fin N → Fin 2 → ℕ) (nf : Fin N → Fin 3 → ℕ)
    (hle : ∀ m n, ∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j ≤ E0)
    (m n : Fin N) : IsIntegral ℤ (gammaEntry A E0 β mf nf m n) :=
  isIntegral_gamma A E0 β hb (mf m) (nf n) (hle m n)

/-- `γ_{m,n}` 在嵌入下的值。 -/
theorem map_gammaEntry {E : Type*} [CommRing E] {N : ℕ} (ι : E →+* ℂ) (A E0 : ℕ)
    {x : Fin 2 → ℝ} {y : Fin 3 → ℝ} {β : Fin 2 → Fin 3 → E}
    (hβ : ∀ i j, ι (β i j) = (A : ℂ) * ((Real.exp (x i * y j) : ℝ) : ℂ))
    (mf : Fin N → Fin 2 → ℕ) (nf : Fin N → Fin 3 → ℕ)
    (hle : ∀ m n, ∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j ≤ E0)
    (m n : Fin N) :
    ι (gammaEntry A E0 β mf nf m n) =
      (A : ℂ) ^ E0 *
        ((Real.exp ((∑ i : Fin 2, (mf m i : ℝ) * x i) *
          (∑ j : Fin 3, (nf n j : ℝ) * y j)) : ℝ) : ℂ) := by
  rw [gammaEntry, map_mul, map_pow, map_prod_pow_exp_scaled ι A x y β hβ]
  simp only [map_natCast]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hle m n)]

end SixExponentials
end FormalDerivativeSchanuel
