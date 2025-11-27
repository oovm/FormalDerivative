import FormalDerivativeRiemann.KummerNormBridge

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Kummer 点数误差的 Euler 系数表达式（逻辑块 G5c）

把 G5b 的特征和桥接到真实点数：扩域 `K/k`（`#K = #k^j`）上 Kummer 覆盖
`y^m = D(x)`（`D` 视为 `k[X]` 中的多项式，`m ∣ #kˣ`）的仿射点数误差等于
基域非平凡扭特征的 Euler 系数和。

* `kummerChar_one`：`kummerChar 1 = 1`（平凡特征零延拓仍为平凡）；
* `eval_map_eq_aeval`：`(D.map (algebraMap k K)).eval x = aeval x D`；
* `charSum_eq_sum_charAt`：`charSum ψ (D.map …) = Σ_x charAt ψ (D(x))`；
* `kummer_pointError_eq_sum_BQ`（主定理）：
  `N_aff(K) − #K = Σ_{φ∈Xm k m, φ≠1} B_j(kummerRes φ D)`。

装配：`kummer_affine_decomp'`（K 侧）→ 逐项换成 `charAt` 和 →
整体和相等（G5b 的 `sum_charSumK_eq_sum_BQ`）→ 平凡项两边都等于 `#K − Z_K` 消去。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar
open scoped BigOperators

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k]
  [Field K] [Fintype K] [DecidableEq K] [Algebra k K] {m : ℕ}

/-- 平凡特征经零延拓仍为平凡特征。 -/
theorem kummerChar_one :
    kummerChar (1 : MulChar kˣ ℂ) = (1 : MulChar k ℂ) := by
  classical
  apply MulChar.ext'
  intro a
  by_cases ha : a = 0
  · rw [ha, kummerChar_zero, MulChar.map_zero]
  · have haeq : ((Units.mk0 a ha : kˣ) : k) = a := rfl
    rw [← haeq, kummerChar_apply_unit]
    rw [MulChar.one_apply (R := kˣ) (x := Units.mk0 a ha)
        (isUnit_iff_exists_inv.mpr ⟨(Units.mk0 a ha)⁻¹, mul_inv_cancel _⟩),
      MulChar.one_apply (R := k) (x := ((Units.mk0 a ha : kˣ) : k)) ⟨Units.mk0 a ha, rfl⟩]

/-- 基域多项式沿系数映射到 `K` 后逐点取值不变。 -/
theorem eval_map_eq_aeval (D : k[X]) (x : K) :
    (D.map (algebraMap k K)).eval x = aeval x D := by
  rw [Polynomial.eval_map]
  rfl

/-- 迹和的 `charAt` 形式（把依赖证明的 `if` 换成 `charAt`）。 -/
theorem charSum_eq_sum_charAt (ψ : Xm K m) (D : k[X]) :
    charSum (F := K) ψ.1 (D.map (algebraMap k K))
      = ∑ x : K, charAt ψ (aeval x D) := by
  classical
  unfold charSum
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have heval := eval_map_eq_aeval (K := K) D x
  unfold charAt
  by_cases hx : aeval x D = 0
  · have hx' : (D.map (algebraMap k K)).eval x = 0 := by rw [heval, hx]
    rw [dif_pos hx', dif_pos hx]
  · have hx' : ¬ (D.map (algebraMap k K)).eval x = 0 := by rw [heval]; exact hx
    rw [dif_neg hx', dif_neg hx]
    have hu : Units.mk0 ((D.map (algebraMap k K)).eval x) hx'
        = Units.mk0 (aeval x D) hx := by
      ext
      rw [Units.val_mk0, Units.val_mk0, heval]
    rw [hu]

/-- 平凡扭特征的点贡献：`charAt 1 a = kummerChar 1 (N a)`。 -/
theorem charAt_one_eq (D : k[X]) (x : K) :
    charAt (oneXm K m) (aeval x D)
      = kummerChar (oneXm k m).1 (Algebra.norm k (aeval x D)) := by
  classical
  by_cases hx : aeval x D = 0
  · unfold charAt
    rw [dif_pos hx, hx, Algebra.norm_zero, kummerChar_zero]
  · unfold charAt
    rw [dif_neg hx]
    change (1 : MulChar Kˣ ℂ) (Units.mk0 (aeval x D) hx)
      = kummerChar (1 : MulChar kˣ ℂ) (Algebra.norm k (aeval x D))
    rw [kummerChar_one]
    have hnormne : Algebra.norm k (aeval x D) ≠ 0 := (Algebra.norm_ne_zero_iff).mpr hx
    rw [MulChar.one_apply (R := Kˣ) (x := Units.mk0 (aeval x D) hx)
        ⟨Units.mk (Units.mk0 (aeval x D) hx) (Units.mk0 (aeval x D) hx)⁻¹
          (by group) (by group), rfl⟩,
      MulChar.one_apply (R := k) (x := Algebra.norm k (aeval x D))
        ⟨Units.mk0 (Algebra.norm k (aeval x D)) hnormne, rfl⟩]

/-- **Kummer 点数误差 = 非平凡扭特征的 Euler 系数和**。 -/
theorem kummer_pointError_eq_sum_BQ (D : k[X]) {j : ℕ}
    (hm : m ∣ Fintype.card kˣ) (hm0 : 0 < m) (hj : 1 ≤ j)
    (hcard : Fintype.card K = Fintype.card k ^ j) :
    ((NaffK (F := K) m (D.map (algebraMap k K)) : ℂ) - (Fintype.card K : ℂ))
      = ∑ φ ∈ (Finset.univ : Finset (Xm k m)).erase (oneXm k m),
          BQ (kummerRes φ.1 D) j := by
  classical
  -- 扩域上 `m ∣ #Kˣ`
  have hmK : m ∣ Fintype.card Kˣ := by
    have hk1 : m ∣ Fintype.card k - 1 := by
      rw [← Fintype.card_units (α := k)]
      exact hm
    have hdvd : m ∣ Fintype.card k ^ j - 1 :=
      hk1.trans (sub_one_dvd_pow_sub_one (q := Fintype.card k)
        (le_of_lt Fintype.one_lt_card) j)
    calc m ∣ Fintype.card k ^ j - 1 := hdvd
      _ = Fintype.card K - 1 := by rw [← hcard]
      _ = Fintype.card Kˣ := (Fintype.card_units (α := K)).symm
  -- K 侧点数分解
  have hdecomp := kummer_affine_decomp' (F := K) hmK hm0 (D.map (algebraMap k K))
  -- 逐项换成 charAt 和
  have heraseK : (∑ ψ ∈ (Finset.univ : Finset (Xm K m)).erase (oneXm K m),
      charSum (F := K) ψ.1 (D.map (algebraMap k K)))
      = (∑ ψ : Xm K m, ∑ x : K, charAt ψ (aeval x D))
        - ∑ x : K, charAt (oneXm K m) (aeval x D) := by
    rw [Finset.sum_congr rfl (fun ψ _ => charSum_eq_sum_charAt ψ D)]
    have h := Finset.sum_erase_add (Finset.univ : Finset (Xm K m))
      (fun ψ => ∑ x : K, charAt ψ (aeval x D)) (Finset.mem_univ (oneXm K m))
    rw [← h]
    ring
  have herasek : (∑ φ ∈ (Finset.univ : Finset (Xm k m)).erase (oneXm k m),
      BQ (kummerRes φ.1 D) j)
      = (∑ φ : Xm k m, BQ (kummerRes φ.1 D) j)
        - BQ (kummerRes (oneXm k m).1 D) j := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Xm k m))
      (fun φ => BQ (kummerRes φ.1 D) j) (Finset.mem_univ (oneXm k m))
    rw [← h]
    ring
  -- 整体桥（G5b）
  have hfull := sum_charSumK_eq_sum_BQ (K := K) (m := m) D hm hm0 hj hcard
  -- 平凡项两边相等
  have htriv : (∑ x : K, charAt (oneXm K m) (aeval x D))
      = BQ (kummerRes (oneXm k m).1 D) j := by
    rw [show (∑ x : K, charAt (oneXm K m) (aeval x D))
        = ∑ x : K, kummerChar (oneXm k m).1 (Algebra.norm k (aeval x D)) from
      Finset.sum_congr rfl (fun x _ => charAt_one_eq D x)]
    exact sum_kummerChar_norm_eq_BQ (oneXm k m).1 D j hj hcard
  rw [hdecomp, heraseK, herasek, hfull, htriv]

end Kummer
end FormalDerivativeRiemann
