import FormalDerivativeRiemann.OddCharClosed

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 函数域 Riemann 猜想：曲线 `y² = x(x−1)(x−2)`

本文件把导子化证明链组装成最终陈述。对任意奇特征有限域 `F`（`q = #F`）：

* `NaffM_eq_card_add_Sq`：实际仿射点数 `N_aff = q + S_q`；
* `hasse_affine`、`hasse_projective`：Hasse 双侧界
  `|N_aff − q| ≤ 2√q`、`|#E(F) − (q+1)| ≤ 2√q`；
* `NaffM_eq_card_add_BQ`：任意有限扩域 `K/k` 的点数由基域 L 系数给出
  `N_aff(K) = #K + B_j`；
* `LQ_eq_poly`、`LQ_root_normSq`、`LQ_critical_line`：`L_Q(u) = 1 + S_q u + q u²`，
  零点满足 `‖u‖² = q⁻¹`，且 `u = q^{-s}` 时 `Re s = 1/2`；
* `LQ_functional`、`LQ_root_reciprocal`、`LQ_root_conj`：函数方程与根的封闭性。

证明链实际消费的形式导数事实：

* `double_countingQ`：`uL′/L` 的逐系数有限双计数恒等式；
* `AQ_eq_zero`：三次模 `X(X−1)(X−2)` 的余类抵消，使 `L` 至多二次；
* `Sq_eq_BQ`：素幂点数与导数系数 `B_j` 的识别；
* `Sq_sq_le`：二次特征和的平方根界，给出判别式非正。

前三项把 `L_Q` 确定成二次多项式，最后一项使两个特征根互为共轭且模长 `√q`，
于是零点落在 `|u| = q^{-1/2}`，即 `Re s = 1/2`。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial
open scoped BigOperators

/-- 曲线 `y² = x(x−1)(x−2)` 的仿射点数。 -/
noncomputable def NaffM (F : Type*) [Field F] [Fintype F] [DecidableEq F] : ℕ :=
  (Finset.univ.filter (fun p : F × F => p.2 ^ 2 = p.1 * (p.1 - 1) * (p.1 - 2))).card

section PointCount

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **点数读数**：`N_aff = q + S_q`。 -/
theorem NaffM_eq_card_add_Sq (hF : ringChar F ≠ 2) :
    (NaffM F : ℤ) = Fintype.card F + Sq F := by
  unfold NaffM
  rw [card_pts_eq (K := F) hF (fun x : F => x * (x - 1) * (x - 2)),
    sum_M_eq_Sq]

/-- `S_q` 的平方根界：`|S_q| ≤ 2√q`。 -/
theorem abs_Sq_le (hF : ringChar F ≠ 2) :
    |(Sq F : ℝ)| ≤ 2 * Real.sqrt (Fintype.card F : ℝ) := by
  have hsq := Sq_sq_le (F := F) hF
  have hsqR : (Sq F : ℝ) ^ 2 ≤ 4 * (Fintype.card F : ℝ) := by
    exact_mod_cast hsq
  calc |(Sq F : ℝ)| = Real.sqrt ((Sq F : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (4 * (Fintype.card F : ℝ)) := Real.sqrt_le_sqrt hsqR
    _ = 2 * Real.sqrt (Fintype.card F : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num

/-- **Hasse 界（仿射形式）**：`|N_aff − q| ≤ 2√q`。 -/
theorem hasse_affine (hF : ringChar F ≠ 2) :
    |(NaffM F : ℝ) - (Fintype.card F : ℝ)|
      ≤ 2 * Real.sqrt (Fintype.card F : ℝ) := by
  have hcount := NaffM_eq_card_add_Sq (F := F) hF
  have hdiff : (NaffM F : ℝ) - (Fintype.card F : ℝ) = (Sq F : ℝ) := by
    have hc : (NaffM F : ℝ) = (Fintype.card F : ℝ) + (Sq F : ℝ) := by
      exact_mod_cast hcount
    linarith
  rw [hdiff]
  exact abs_Sq_le (F := F) hF

/-- **Hasse 界（射影形式）**：`|#E(F) − (q+1)| ≤ 2√q`，
其中射影点数按仿射点加唯一无穷远点计。 -/
theorem hasse_projective (hF : ringChar F ≠ 2) :
    |((NaffM F : ℝ) + 1) - ((Fintype.card F : ℝ) + 1)|
      ≤ 2 * Real.sqrt (Fintype.card F : ℝ) := by
  convert hasse_affine (F := F) hF using 2 <;> ring

/-- `y² = x³ − x` 的仿射 Hasse 界（与 `y² = x(x−1)(x−2)` 平移等价）。 -/
theorem hasse_affine_cubic (hF : ringChar F ≠ 2) :
    |((Finset.univ.filter (fun p : F × F => p.2 ^ 2 = p.1 ^ 3 - p.1)).card : ℝ)
        - (Fintype.card F : ℝ)|
      ≤ 2 * Real.sqrt (Fintype.card F : ℝ) := by
  have hcount := card_curve_aff (F := F) hF
  have hdiff :
      ((Finset.univ.filter (fun p : F × F => p.2 ^ 2 = p.1 ^ 3 - p.1)).card : ℝ)
        - (Fintype.card F : ℝ) = (Sq F : ℝ) := by
    have hc : ((Finset.univ.filter
        (fun p : F × F => p.2 ^ 2 = p.1 ^ 3 - p.1)).card : ℝ)
        = (Fintype.card F : ℝ) + (Sq F : ℝ) := by
      exact_mod_cast hcount
    linarith
  rw [hdiff]
  exact abs_Sq_le (F := F) hF

end PointCount

section Extension

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k]
  [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-- **Euler 桥（点数形式）**：`N_aff(K) = #K + B_j`，其中 `B_j` 是基域 L 函数的
对数导数系数。 -/
theorem NaffM_eq_card_add_BQ (j : ℕ) (hj : 1 ≤ j) (hk : ringChar k ≠ 2)
    (hcard : Fintype.card K = Fintype.card k ^ j) :
    (NaffM K : ℂ) = (Fintype.card K : ℂ) + BQ (chiQC k) j := by
  have hkK : ringChar K ≠ 2 := by
    rw [← Algebra.ringChar_eq k K]
    exact hk
  have hcount : (NaffM K : ℂ) = (Fintype.card K : ℂ) + (Sq K : ℂ) := by
    exact_mod_cast NaffM_eq_card_add_Sq (F := K) hkK
  rw [hcount, Sq_eq_BQ (k := k) (K := K) j hj hk hcard]

end Extension

section CriticalLine

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 局部函数方程：`L_Q(u) = q u² L_Q(1/(q u))`。 -/
theorem LQ_functional (hF : ringChar F ≠ 2) {u : ℂ} (hu : u ≠ 0) :
    (Fintype.card F : ℂ) * u ^ 2 * LQ F (1 / ((Fintype.card F : ℂ) * u)) = LQ F u := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := F))
  rw [LQ_eq_poly hF, LQ_eq_poly hF]
  field_simp [hq, hu]
  ring

/-- 根在 `u ↦ 1/(q u)` 下封闭。 -/
theorem LQ_root_reciprocal (hF : ringChar F ≠ 2) {u : ℂ} (hu : u ≠ 0)
    (h : LQ F u = 0) : LQ F (1 / ((Fintype.card F : ℂ) * u)) = 0 := by
  have hfe := LQ_functional (F := F) hF hu
  rw [h] at hfe
  have hq : (Fintype.card F : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := F))
  exact (mul_eq_zero.mp hfe).resolve_left (mul_ne_zero hq (pow_ne_zero 2 hu))

/-- 共轭保持 `L_Q`：系数都是实整数。 -/
theorem LQ_conj (hF : ringChar F ≠ 2) (u : ℂ) :
    (starRingEnd ℂ) (LQ F u) = LQ F ((starRingEnd ℂ) u) := by
  rw [LQ_eq_poly hF, LQ_eq_poly hF]
  simp [map_add, map_mul, map_pow]

/-- 根对复共轭封闭。 -/
theorem LQ_root_conj (hF : ringChar F ≠ 2) {u : ℂ} (h : LQ F u = 0) :
    LQ F ((starRingEnd ℂ) u) = 0 := by
  rw [← LQ_conj (F := F) hF u, h, map_zero]

/-- **函数域 Riemann 猜想（本曲线）**：L 函数二次、零点模长 `q^{-1/2}`、
临界线 `Re s = 1/2`。 -/
theorem functionField_RH (hF : ringChar F ≠ 2) :
    (∀ u : ℂ, LQ F u = 1 + (Sq F : ℂ) * u + (Fintype.card F : ℂ) * u ^ 2) ∧
    (∀ u : ℂ, LQ F u = 0 → ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹) ∧
    (∀ s : ℂ, LQ F ((Fintype.card F : ℂ) ^ (-s)) = 0 → s.re = 1 / 2) :=
  ⟨LQ_eq_poly hF,
    fun _ hu => LQ_root_normSq hF hu,
    fun _ h => LQ_critical_line hF h⟩

end CriticalLine

end FormalDerivativeRiemann
