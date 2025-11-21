import FormalDerivativeRiemann.GeneralCubicEuler

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Kummer 扭特征的欧拉系数读数（逻辑块 G5a）

超椭圆族（二次特征 `chiResC`）的欧拉系数机器已在
`GeneralCubicEuler.sum_quadraticChar_aeval_eq_BQ` 落地：对任意次扩张 `K/k`，

`Σ_{x∈K} η_K(M(x)) = B_j(χ_M)`，`χ_M(P) = η(Res(P, M))`。

本文件把同一读数推广到**任意乘法特征** `φ : MulChar kˣ ℂ`（Kummer 扭特征）：

* `kummerChar φ`：把单位群特征零延拓到域上的乘法特征（`0 ↦ 0`）；
* `kummerRes φ D P = φ(Res(P, D))`：结式读出的欧拉系数；
* `kummerChar_norm_eq_res_pow`：逐元素恒等式
  `φ(N_{K/k}(D(x))) = kummerRes φ D (minpoly k x)^(j / deg minpoly)`，
  其中 `N_{K/k}(D(x)) = Res(minpoly k x, D)^(j/d)`（`norm_aeval_resultant`）；
* `sum_kummerChar_norm_eq_BQ`（主定理）：
  `Σ_{x∈K} φ(N_{K/k}(D(x))) = B_j(kummerRes φ D)`。

`D(x) = 0` 处范数为零，`kummerChar` 在零处取零，故左端正是非分歧迹和
`Σ_{D(x)≠0} φ(N_{K/k}(D(x)))`。

这是 G5（Kummer zeta 的 Euler 乘积分解）的 Euler 系数侧：
剩余的点数桥 `N_aff(K) − #K = Σ_{φ≠1} B_j(kummerRes φ D)`
需要 `X_m(k) ≅ X_m(K)` 的范数提升双射，留作 G5b。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar
open scoped BigOperators

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k]
  [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-! ## 零延拓与结式读数 -/

/-- 把单位群上的乘法特征零延拓为域上的乘法特征。 -/
noncomputable def kummerChar (φ : MulChar kˣ ℂ) : MulChar k ℂ :=
  MulChar.ofUnitHom φ.toMonoidHom.toHomUnits

/-- `kummerChar` 在单位上的取值就是原特征。 -/
theorem kummerChar_apply_unit (φ : MulChar kˣ ℂ) (a : kˣ) :
    kummerChar φ (a : k) = φ a := by
  simp [kummerChar]

/-- `kummerChar` 在零处取零（`map_nonunit'`）。 -/
theorem kummerChar_zero (φ : MulChar kˣ ℂ) : kummerChar φ (0 : k) = 0 :=
  MulChar.map_zero _

/-- 结式读出的欧拉系数：`χ(P) = φ(Res(P, D))`，非单位（含零）取零。 -/
noncomputable def kummerRes (φ : MulChar kˣ ℂ) (D : k[X]) (P : k[X]) : ℂ :=
  kummerChar φ (P.resultant D)

/-- `kummerRes` 在 `P = 1` 处取 `1`。 -/
theorem kummerRes_one (φ : MulChar kˣ ℂ) (D : k[X]) : kummerRes φ D 1 = 1 := by
  unfold kummerRes
  simp

/-- `kummerRes` 对第一个变元完全乘法（`D` 非常数）。 -/
theorem kummerRes_mul (φ : MulChar kˣ ℂ) (D P Q : k[X]) (hD : 0 < D.natDegree) :
    kummerRes φ D (P * Q) = kummerRes φ D P * kummerRes φ D Q := by
  unfold kummerRes
  classical
  by_cases hP : P = 0
  · subst hP
    simp [hD.ne']
  by_cases hQ : Q = 0
  · subst hQ
    simp [hD.ne']
  rw [natDegree_mul hP hQ, resultant_mul_left P Q D D.natDegree le_rfl, map_mul]

/-! ## 逐元素恒等式与主定理 -/

/-- **范数读结式**：`φ(N_{K/k}(D(x))) = kummerRes φ D (minpoly k x)^(j/d)`。 -/
theorem kummerChar_norm_eq_res_pow (φ : MulChar kˣ ℂ) (D : k[X]) {j : ℕ}
    (hfin : Module.finrank k K = j) (x : K) :
    kummerChar φ (Algebra.norm k (aeval x D))
      = kummerRes φ D (minpoly k x) ^ (j / (minpoly k x).natDegree) := by
  rw [kummerRes, norm_aeval_resultant j hfin x D, map_pow]

/-- **Kummer 扭特征的欧拉系数读数**：
`Σ_{x∈K} φ(N_{K/k}(D(x))) = B_j(kummerRes φ D)`。 -/
theorem sum_kummerChar_norm_eq_BQ (φ : MulChar kˣ ℂ) (D : k[X])
    (j : ℕ) (hj : 1 ≤ j) (hcard : Fintype.card K = Fintype.card k ^ j) :
    (∑ x : K, kummerChar φ (Algebra.norm k (aeval x D)))
      = BQ (kummerRes φ D) j := by
  classical
  have hfin : Module.finrank k K = j := finrank_eq_of_card_pow hcard
  have hstep : ∀ x : K,
      kummerChar φ (Algebra.norm k (aeval x D))
      = ∑ P ∈ irrMonicFinsetLEQ (k := k) j,
          (if minpoly k x = P then kummerRes φ D P ^ (j / P.natDegree) else 0) := by
    intro x
    have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
    have hmem : minpoly k x ∈ irrMonicFinsetLEQ (k := k) j := by
      rw [mem_irrMonicFinsetLEQ]
      exact ⟨minpoly.monic hx, minpoly.irreducible hx,
        Nat.le_of_dvd (by omega) (minpoly_natDegree_dvd_gen j hcard x)⟩
    rw [kummerChar_norm_eq_res_pow φ D hfin x]
    rw [Finset.sum_eq_single (minpoly k x)]
    · rw [if_pos rfl]
    · intro P _ hP
      rw [if_neg (fun h => hP h.symm)]
    · exact fun hnot => absurd hmem hnot
  rw [Finset.sum_congr rfl (fun x _ => hstep x), Finset.sum_comm]
  have hinner : ∀ P ∈ irrMonicFinsetLEQ (k := k) j,
      (∑ x : K, (if minpoly k x = P
        then kummerRes φ D P ^ (j / P.natDegree) else 0))
        = (if P.natDegree ∣ j
            then (P.natDegree : ℂ) * kummerRes φ D P ^ (j / P.natDegree)
            else 0) := by
    intro P hP
    obtain ⟨hPm, hPi, -⟩ := mem_irrMonicFinsetLEQ.mp hP
    have hcard' := card_minpoly_fiber_gen j hcard hPm hPi
    rw [← Finset.sum_filter, Finset.sum_const, hcard', nsmul_eq_mul]
    by_cases hdj : P.natDegree ∣ j
    · rw [if_pos hdj, if_pos hdj]
    · rw [if_neg hdj, if_neg hdj, Nat.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl hinner]
  exact sum_irrMonicFinsetLEQ_BQ (kummerRes φ D) j hj

end Kummer
end FormalDerivativeRiemann
