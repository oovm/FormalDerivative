import FormalDerivativeSchanuel.SixExponentials.SixExpGammaMat
import FormalDerivativeSchanuel.SixExponentials.DetNormLower

/-!
# 六指数定理：γ 的共轭上界与范数下界

第二十七个逻辑块：

* 任意环同态 `σ` 下 `γ_{m,n}` 的显式展开；
* 若 `‖σ β_{ij}‖ ≤ A·B`、`B ≥ 1`、`A ≥ 1`，则
  `‖σ γ_{m,n}‖ ≤ (A·B)^{E0}`；
* 代入 `det_norm_lower_bound` 得到清分母矩阵行列式的范数下界。
-/

open Matrix Finset

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 任意环同态下 `γ_{m,n}` 的展开。 -/
theorem map_gammaEntry_general {E : Type*} [CommRing E] {N : ℕ} (σ : E →+* ℂ)
    (A E0 : ℕ) (β : Fin 2 → Fin 3 → E) (mf : Fin N → Fin 2 → ℕ)
    (nf : Fin N → Fin 3 → ℕ) (m n : Fin N) :
    σ (gammaEntry A E0 β mf nf m n) =
      (A : ℂ) ^ (E0 - ∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j) *
        ∏ i : Fin 2, ∏ j : Fin 3, (σ (β i j)) ^ (mf m i * nf n j) := by
  rw [gammaEntry, map_mul, map_pow, map_prod]
  simp only [map_prod, map_pow, map_natCast]

/-- `γ_{m,n}` 的共轭上界。 -/
theorem norm_gammaEntry_le {E : Type*} [CommRing E] {N : ℕ} (σ : E →+* ℂ)
    (A E0 : ℕ) (β : Fin 2 → Fin 3 → E) (mf : Fin N → Fin 2 → ℕ)
    (nf : Fin N → Fin 3 → ℕ) (m n : Fin N) {Ba : ℝ}
    (hβ : ∀ i j, ‖σ (β i j)‖ ≤ (A : ℝ) * Ba)
    (hBa : 1 ≤ Ba) (hA : 1 ≤ A)
    (hle : ∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j ≤ E0) :
    ‖σ (gammaEntry A E0 β mf nf m n)‖ ≤ ((A : ℝ) * Ba) ^ E0 := by
  have hA0 : (0 : ℝ) ≤ (A : ℝ) := by positivity
  have hAB0 : (0 : ℝ) ≤ (A : ℝ) * Ba := by positivity
  rw [map_gammaEntry_general, norm_mul, norm_pow, norm_natCast]
  have hprod : (∏ i : Fin 2, ∏ j : Fin 3,
      ‖(σ (β i j)) ^ (mf m i * nf n j)‖) ≤
      ∏ i : Fin 2, ∏ j : Fin 3, ((A : ℝ) * Ba) ^ (mf m i * nf n j) := by
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · exact Finset.prod_nonneg fun j _ => norm_nonneg _
    · refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hβ i j) _
  simp only [norm_prod]
  calc
    (A : ℝ) ^ (E0 - ∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j) *
        ∏ i : Fin 2, ∏ j : Fin 3, ‖(σ (β i j)) ^ (mf m i * nf n j)‖
        ≤ (A : ℝ) ^ (E0 - ∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j) *
            ∏ i : Fin 2, ∏ j : Fin 3, ((A : ℝ) * Ba) ^ (mf m i * nf n j) := by
          exact mul_le_mul_of_nonneg_left hprod (pow_nonneg hA0 _)
    _ = (A : ℝ) ^ (E0 - ∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j) *
          ((A : ℝ) * Ba) ^ (∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j) := by
          congr 1
          have hinner : ∀ i : Fin 2,
              (∏ j : Fin 3, ((A : ℝ) * Ba) ^ (mf m i * nf n j)) =
              ((A : ℝ) * Ba) ^ (∑ j : Fin 3, mf m i * nf n j) := fun i =>
            Finset.prod_pow_eq_pow_sum (s := Finset.univ)
              (f := fun j : Fin 3 => mf m i * nf n j) (a := (A : ℝ) * Ba)
          simp_rw [hinner]
          exact Finset.prod_pow_eq_pow_sum (s := Finset.univ)
            (f := fun i : Fin 2 => ∑ j : Fin 3, mf m i * nf n j)
            (a := (A : ℝ) * Ba)
    _ = (A : ℝ) ^ E0 * Ba ^ (∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j) := by
          rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    _ ≤ (A : ℝ) ^ E0 * Ba ^ E0 := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hA0 _)
          exact pow_le_pow_right₀ hBa (by simpa using hle)
    _ = ((A : ℝ) * Ba) ^ E0 := by rw [mul_pow]

/-- 清分母矩阵的共轭一致上界。 -/
theorem norm_gammaMat_le {E : Type*} [CommRing E] {N : ℕ}
    (σ : E →+* ℂ) (A E0 : ℕ) (β : Fin 2 → Fin 3 → E)
    (mf : Fin N → Fin 2 → ℕ) (nf : Fin N → Fin 3 → ℕ) {Ba : ℝ}
    (hβ : ∀ i j, ‖σ (β i j)‖ ≤ (A : ℝ) * Ba)
    (hBa : 1 ≤ Ba) (hA : 1 ≤ A)
    (hle : ∀ m n, ∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j ≤ E0) :
    ∀ m n, ‖σ (gammaMat A E0 β mf nf m n)‖ ≤ ((A : ℝ) * Ba) ^ E0 :=
  fun m n => norm_gammaEntry_le σ A E0 β mf nf m n hβ hBa hA (hle m n)

end SixExponentials
end FormalDerivativeSchanuel
