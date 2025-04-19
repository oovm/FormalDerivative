import FormalDerivativeRiemann.FunctionFieldZetaPointCount
import FormalDerivativeRiemann.QuadraticFamily

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 指定曲线的整座扩域塔：一致的平方根估计

`FunctionFieldZetaPointCount` 把扩域点数写成 `N_r = q^r + 1 + BQ_r`。本文件证明
`BQ_r` 由基域二次方程的根 `ρ, ρ̄` 的幂给出，并给出对 `r` **一致**的尖锐界：

* `rhoC_re`、`rhoC_im`、`rho2C_eq_star`：`ρ` 与 `ρ̄` 的实虚部及共轭关系；
* `normSq_rhoC`、`norm_rhoC`：`‖ρ‖ = √q`；
* `BQ_norm_le`：`‖BQ_r‖ ≤ 2·(√q)^r`；
* `tower_pointCount_bound`：`|N_r − (q^r + 1)| ≤ 2·√(q^r)`；
* `tower_numerator_roots`：扩域分子 `1 + BQ_r u + q^r u²` 的根满足
  `‖u‖² = (q^r)⁻¹`。

这把“基域 L 多项式的根 `ρ^r, ρ̄^r`”与“每个扩域的 ζ 分子零点”直接对接，
是 `FunctionFieldZeta` 中 ζ 识别在扩域塔上的尖锐常数版本。本文件不使用
Stepanov 估计，也不使用 `√q ≤ ringChar` 限制；尖锐尺寸来自基域的 Jacobi 和
输入（`Sq_sq_le` → `rhoC_root`）。
-/

namespace FormalDerivativeRiemann

open Polynomial
open scoped BigOperators

section Tower

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- `ρ` 的实部。 -/
theorem rhoC_re : (rhoC k).re = -((Sq k : ℝ)) / 2 := by
  unfold rhoC
  simp [Complex.div_re, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]

/-- `ρ` 的虚部。 -/
theorem rhoC_im : (rhoC k).im
    = (Real.sqrt (4 * (Fintype.card k : ℝ) - (Sq k : ℝ) ^ 2)) / 2 := by
  unfold rhoC
  simp [Complex.div_im, Complex.add_im, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]

/-- `ρ̄` 的实部与 `ρ` 相同。 -/
theorem rho2C_re : (rho2C k).re = -((Sq k : ℝ)) / 2 := by
  rw [rho2C, Complex.sub_re, Complex.neg_re, rhoC_re]
  simp
  ring

/-- `ρ̄` 的虚部是 `ρ` 的相反数。 -/
theorem rho2C_im : (rho2C k).im
    = -(Real.sqrt (4 * (Fintype.card k : ℝ) - (Sq k : ℝ) ^ 2)) / 2 := by
  rw [rho2C, Complex.sub_im, Complex.neg_im, rhoC_im, neg_div]
  simp

/-- `‖ρ‖² = q`。 -/
theorem normSq_rhoC (h2 : ringChar k ≠ 2) :
    Complex.normSq (rhoC k) = (Fintype.card k : ℝ) := by
  have hle : (Sq k : ℝ) ^ 2 ≤ 4 * (Fintype.card k : ℝ) := by
    exact_mod_cast Sq_sq_le (F := k) h2
  have hd : 0 ≤ 4 * (Fintype.card k : ℝ) - (Sq k : ℝ) ^ 2 := by linarith
  have hsq : (Real.sqrt (4 * (Fintype.card k : ℝ) - (Sq k : ℝ) ^ 2)) ^ 2
      = 4 * (Fintype.card k : ℝ) - (Sq k : ℝ) ^ 2 := Real.sq_sqrt hd
  rw [Complex.normSq_apply, rhoC_re, rhoC_im]
  field_simp
  nlinarith [hsq]

/-- `‖ρ̄‖² = q`。 -/
theorem normSq_rho2C (h2 : ringChar k ≠ 2) :
    Complex.normSq (rho2C k) = (Fintype.card k : ℝ) := by
  have hle : (Sq k : ℝ) ^ 2 ≤ 4 * (Fintype.card k : ℝ) := by
    exact_mod_cast Sq_sq_le (F := k) h2
  have hd : 0 ≤ 4 * (Fintype.card k : ℝ) - (Sq k : ℝ) ^ 2 := by linarith
  have hsq : (Real.sqrt (4 * (Fintype.card k : ℝ) - (Sq k : ℝ) ^ 2)) ^ 2
      = 4 * (Fintype.card k : ℝ) - (Sq k : ℝ) ^ 2 := Real.sq_sqrt hd
  rw [Complex.normSq_apply, rho2C_re, rho2C_im]
  field_simp
  nlinarith [hsq]

/-- `‖ρ‖ = √q`。 -/
theorem norm_rhoC (h2 : ringChar k ≠ 2) :
    ‖rhoC k‖ = Real.sqrt (Fintype.card k : ℝ) := by
  have h : ‖rhoC k‖ ^ 2 = (Fintype.card k : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact normSq_rhoC (k := k) h2
  calc ‖rhoC k‖ = Real.sqrt (‖rhoC k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (Fintype.card k : ℝ) := by rw [h]

/-- `‖ρ̄‖ = √q`。 -/
theorem norm_rho2C (h2 : ringChar k ≠ 2) :
    ‖rho2C k‖ = Real.sqrt (Fintype.card k : ℝ) := by
  have h : ‖rho2C k‖ ^ 2 = (Fintype.card k : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact normSq_rho2C (k := k) h2
  calc ‖rho2C k‖ = Real.sqrt (‖rho2C k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (Fintype.card k : ℝ) := by rw [h]

/-- **扩域误差的一致界**：`‖BQ_r‖ ≤ 2·(√q)^r`。 -/
theorem BQ_norm_le (h2 : ringChar k ≠ 2) (r : ℕ) (hr : 1 ≤ r) :
    ‖BQ (chiQC k) r‖ ≤ 2 * (Real.sqrt (Fintype.card k : ℝ)) ^ r := by
  rw [BQ_eq_rhoC k h2 r hr]
  calc ‖-(rhoC k ^ r + rho2C k ^ r)‖ = ‖rhoC k ^ r + rho2C k ^ r‖ := norm_neg _
    _ ≤ ‖rhoC k ^ r‖ + ‖rho2C k ^ r‖ := norm_add_le _ _
    _ = ‖rhoC k‖ ^ r + ‖rho2C k‖ ^ r := by rw [norm_pow, norm_pow]
    _ = (Real.sqrt (Fintype.card k : ℝ)) ^ r
          + (Real.sqrt (Fintype.card k : ℝ)) ^ r := by
        rw [norm_rhoC (k := k) h2, norm_rho2C (k := k) h2]
    _ = 2 * (Real.sqrt (Fintype.card k : ℝ)) ^ r := by ring

/-- `ρ̄` 是 `ρ` 的复共轭。 -/
theorem rho2C_eq_star : rho2C k = (starRingEnd ℂ) (rhoC k) := by
  apply Complex.ext
  · rw [rho2C_re, starRingEnd_apply, RCLike.star_def]
    simp [Complex.conj_re, rhoC_re]
  · rw [rho2C_im, starRingEnd_apply, RCLike.star_def]
    simp [Complex.conj_im, rhoC_im, neg_div]

/-- `BQ_r` 是实数。 -/
theorem BQ_im_eq_zero (h2 : ringChar k ≠ 2) (r : ℕ) (hr : 1 ≤ r) :
    (BQ (chiQC k) r).im = 0 := by
  have him_star : ∀ z : ℂ, ((starRingEnd ℂ) z).im = -z.im := by
    intro z
    rw [starRingEnd_apply, RCLike.star_def]
    exact Complex.conj_im z
  have hconj : (starRingEnd ℂ) (rhoC k ^ r) = rho2C k ^ r := by
    rw [map_pow, ← rho2C_eq_star]
  calc (BQ (chiQC k) r).im
      = (-(rhoC k ^ r + (starRingEnd ℂ) (rhoC k ^ r))).im := by
        rw [BQ_eq_rhoC k h2 r hr, ← hconj]
    _ = -((rhoC k ^ r).im + ((starRingEnd ℂ) (rhoC k ^ r)).im) := by simp
    _ = 0 := by rw [him_star]; ring

/-- 扩域分子写成实系数 `familyL`。 -/
theorem tower_familyL_eq (h2 : ringChar k ≠ 2) (r : ℕ) (hr : 1 ≤ r) (u : ℂ) :
    familyL ((Fintype.card k : ℝ) ^ r) (-((BQ (chiQC k) r).re)) u
      = 1 + (BQ (chiQC k) r) * u
        + ((Fintype.card k : ℂ) ^ r) * u ^ 2 := by
  have him := BQ_im_eq_zero (k := k) h2 r hr
  have hBQ : BQ (chiQC k) r = (((BQ (chiQC k) r).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [him]
  unfold familyL
  rw [hBQ]
  push_cast
  simp

end Tower

/-! ## 塔上的点数界与分子零点 -/

section TowerCount

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- `(√q)^r = √(q^r)`。 -/
theorem tower_sqrt_pow_eq (r : ℕ) :
    (Real.sqrt (Fintype.card k : ℝ)) ^ r
      = Real.sqrt ((Fintype.card k : ℝ) ^ r) := by
  induction r with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, ← Real.sqrt_mul (by positivity), ← pow_succ]

/-- **塔上一致的点数界**：`|N_r − (q^r + 1)| ≤ 2·√(q^r)`，常数与 `r` 无关。 -/
theorem tower_pointCount_bound (h2 : ringChar k ≠ 2) (r : ℕ) (hr : 1 ≤ r) :
    |(Nproj (k := k) p r : ℝ) - ((Fintype.card k : ℝ) ^ r + 1)|
      ≤ 2 * Real.sqrt ((Fintype.card k : ℝ) ^ r) := by
  have hcount := Nproj_eq (k := k) p r hr h2
  have hdiff : (Nproj (k := k) p r : ℝ) - ((Fintype.card k : ℝ) ^ r + 1)
      = (BQ (chiQC k) r).re := by
    have h := congrArg Complex.re hcount
    have hqre : ((↑(Fintype.card k) : ℂ) ^ r).re = (Fintype.card k : ℝ) ^ r := by
      rw [← Complex.ofReal_natCast (Fintype.card k), ← Complex.ofReal_pow,
        Complex.ofReal_re]
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re] at h
    rw [hqre] at h
    linarith
  rw [hdiff, ← tower_sqrt_pow_eq (k := k) r]
  exact (Complex.abs_re_le_norm _).trans (BQ_norm_le (k := k) h2 r hr)

/-- **塔上一致的分子零点**：扩域分子 `1 + BQ_r u + q^r u²` 的根满足
`‖u‖² = (q^r)⁻¹`。 -/
theorem tower_numerator_roots (h2 : ringChar k ≠ 2) (r : ℕ) (hr : 1 ≤ r) :
    ∀ u : ℂ,
      1 + (BQ (chiQC k) r) * u + ((Fintype.card k : ℂ) ^ r) * u ^ 2 = 0 →
      ‖u‖ ^ 2 = (((Fintype.card k : ℝ) ^ r))⁻¹ := by
  intro u hu
  have hq : 0 < (Fintype.card k : ℝ) ^ r :=
    pow_pos (by exact_mod_cast Fintype.card_pos) r
  have hfam : familyL ((Fintype.card k : ℝ) ^ r) (-((BQ (chiQC k) r).re)) u = 0 := by
    rw [tower_familyL_eq (k := k) h2 r hr u]
    exact hu
  have hB := BQ_norm_le (k := k) h2 r hr
  have ha2 : (-((BQ (chiQC k) r).re)) ^ 2 ≤ 4 * ((Fintype.card k : ℝ) ^ r) := by
    have h1 : |(BQ (chiQC k) r).re| ≤ ‖BQ (chiQC k) r‖ := Complex.abs_re_le_norm _
    have h2' : |(BQ (chiQC k) r).re| ≤ 2 * Real.sqrt ((Fintype.card k : ℝ) ^ r) := by
      rw [← tower_sqrt_pow_eq (k := k) r]
      exact h1.trans hB
    have h3 : ((BQ (chiQC k) r).re) ^ 2 ≤
        (2 * Real.sqrt ((Fintype.card k : ℝ) ^ r)) ^ 2 := by
      rw [show ((BQ (chiQC k) r).re) ^ 2 = |(BQ (chiQC k) r).re| ^ 2 from
        (sq_abs _).symm]
      exact pow_le_pow_left₀ (abs_nonneg _) h2' 2
    have h4 : (2 * Real.sqrt ((Fintype.card k : ℝ) ^ r)) ^ 2
        = 4 * ((Fintype.card k : ℝ) ^ r) := by
      rw [mul_pow, Real.sq_sqrt hq.le]
      norm_num
    rw [neg_sq]
    linarith
  exact familyL_root_normSq hq ha2 hfam

end TowerCount

end FormalDerivativeRiemann
