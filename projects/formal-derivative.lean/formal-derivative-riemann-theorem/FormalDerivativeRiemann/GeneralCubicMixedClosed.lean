import FormalDerivativeRiemann.GeneralCubicMixedA2
import FormalDerivativeRiemann.GeneralCubicZetaGen
import FormalDerivativeRiemann.QuadraticFamily
import FormalDerivativeRiemann.FunctionFieldPowerSum

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 混合三次模的 L 多项式闭合、临界线与整塔接口

设 `k` 是奇特征有限域，`f = (X-c)·g`，`g` 首一不可约二次（`g = X²+αX+β`）。
本文件把 `A2_mixed_eq_card`（`A_2 = q`）打包成与 `GeneralCubicIrredClosed`
平行的混合情形结构识别：

* `AQ_mixed_two`：`A_2 = q`；
* `LQmixed_eq_poly`：`L(u) = Σ_n A_n u^n = 1 + A_1 u + q u²`；
* `LserGen_eq_LmixedSer`、`ZserGen_eq_Lmixed_ratio`：`L` 与 `Z` 的闭式；
* `Lmixed_root_normSq`、`Lmixed_critical_line`：尺寸输入 `A_1²≤4q` 下，
  分子零点满足 `‖u‖²=q⁻¹`，写 `u=q^{-s}` 时 `Re s = 1/2`；
* `BQ_eq_neg_powerSum`：整塔幂和恒等式 `B_r = -(α^r+β^r)`；
* `Lmixed_root_normSq_of_tower_bound`、
  `Lmixed_critical_line_of_tower_bound`：整塔一致点数界
  `|B_r| ≤ C q^{r/2}`（`C` 与 `r` 无关）⇒ 尖锐根模长与临界线，
  即 `FunctionFieldPowerSum` 接口在混合三次曲线上的落地。

尺寸侧（整塔一致 Stepanov/Bombieri 界）仍是独立关口。
-/

namespace FormalDerivativeRiemann

open Polynomial PowerSeries Finset
open scoped BigOperators

section MixedClosed

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- 混合情形 `A_2 = q`（`f = (X-c)·g`，`g` 首一不可约二次）。 -/
theorem AQ_mixed_two (c : k) (g : k[X]) [Fact (Irreducible g)]
    [Fintype (AdjoinRoot g)] [DecidableEq (AdjoinRoot g)]
    (hg : g.Monic) (hirr : Irreducible g) (hdeg : g.natDegree = 2)
    {α β : k} (hgαβ : g = Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X + Polynomial.C β)
    (hk : ringChar k ≠ 2) :
    AQ (chiResC ((Polynomial.X - Polynomial.C c) * g)) 2 = (Fintype.card k : ℂ) :=
  A2_mixed_eq_card c g hg hirr hdeg hgαβ hk

/-- `A_2 = q` 时的 L 幂级数：`1 + A_1 X + q X²`。 -/
noncomputable def LmixedSer (f : k[X]) : ℂ⟦X⟧ :=
  1 + PowerSeries.C (AQ (chiResC f) 1) * PowerSeries.X
    + PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X ^ 2

/-- `A_2 = q` 时 L 的幂级数闭式：`Σ_n A_n u^n = 1 + A_1 u + q u²`。 -/
theorem LQmixed_eq_poly {f : k[X]} (hf : f.Monic) (hdeg : f.natDegree = 3)
    (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ)) (hk : ringChar k ≠ 2) (u : ℂ) :
    (∑' n : ℕ, AQ (chiResC f) n * u ^ n)
      = 1 + AQ (chiResC f) 1 * u + (Fintype.card k : ℂ) * u ^ 2 := by
  rw [tsum_eq_sum (s := Finset.range 3) (fun n hn => by
    have h3 : 3 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
    rw [AQ_eq_zero_of_cubic hf hdeg hk n h3, zero_mul])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, AQ_zero_of_cubic f, h2,
    pow_zero, pow_one, pow_two, one_mul, zero_add]

/-- `LserGen = LmixedSer`（用 `A_2=q`）。 -/
theorem LserGen_eq_LmixedSer {f : k[X]}
    (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ)) :
    LserGen f = LmixedSer f := by
  unfold LserGen LmixedSer
  rw [h2]

/-- **混合三次的 ζ 闭式**：`Z(u) = L(u)/((1-u)(1-qu))`（`A_2=q`）。 -/
theorem ZserGen_eq_Lmixed_ratio (p : ℕ) [Fact p.Prime] [CharP k p]
    {f : k[X]} (hf : f.Monic) (hdeg : f.natDegree = 3)
    (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ)) (hk : ringChar k ≠ 2) :
    ZserGen f = LmixedSer f * Gs 1 * Gs (Fintype.card k : ℂ) := by
  rw [ZserGen_eq_ratio f hf hdeg hk, LserGen_eq_LmixedSer h2]

/-- `A_2=q` 时的分子多项式值：`L(u) = 1 + A_1 u + q u²`。 -/
noncomputable def LmixedPoly (f : k[X]) (u : ℂ) : ℂ :=
  1 + AQ (chiResC f) 1 * u + (Fintype.card k : ℂ) * u ^ 2

/-- **判别式界下的混合分子零点**：`z=A_1∈ℤ` 且 `z²≤4q` 时，
`1+A_1u+qu²` 的零点满足 `‖u‖²=q⁻¹`。 -/
theorem Lmixed_root_normSq {f : k[X]} {z : ℤ} (hz : AQ (chiResC f) 1 = (z : ℂ))
    (hbound : (z : ℝ) ^ 2 ≤ 4 * (Fintype.card k : ℝ)) {u : ℂ}
    (hu : LmixedPoly f u = 0) : ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hq : (0 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha : (-(z : ℝ)) ^ 2 ≤ 4 * (Fintype.card k : ℝ) := by
    rw [neg_sq]; exact hbound
  have hu' : familyL (Fintype.card k : ℝ) (-(z : ℝ)) u = 0 := by
    rw [show familyL (Fintype.card k : ℝ) (-(z : ℝ)) u
        = LmixedPoly f u by
      unfold familyL LmixedPoly
      rw [hz]
      push_cast
      ring]
    exact hu
  exact familyL_root_normSq hq ha hu'

/-- **混合情形的临界线**：判别式界下，`u=q^{-s}` 的分子零点满足 `Re s=1/2`。 -/
theorem Lmixed_critical_line {f : k[X]} {z : ℤ} (hz : AQ (chiResC f) 1 = (z : ℂ))
    (hbound : (z : ℝ) ^ 2 ≤ 4 * (Fintype.card k : ℝ)) {u s : ℂ}
    (hu : LmixedPoly f u = 0) (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have hq : (1 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have ha : (-(z : ℝ)) ^ 2 ≤ 4 * (Fintype.card k : ℝ) := by
    rw [neg_sq]; exact hbound
  have hu' : familyL (Fintype.card k : ℝ) (-(z : ℝ)) u = 0 := by
    rw [show familyL (Fintype.card k : ℝ) (-(z : ℝ)) u = LmixedPoly f u by
      unfold familyL LmixedPoly
      rw [hz]
      push_cast
      ring]
    exact hu
  exact familyL_critical_line hq ha hu' hs

/-- **整塔幂和恒等式**：若 `α+β = -A_1`、`αβ = q`，则 `B_r = -(α^r+β^r)`。
由 `B_1 = A_1`、`B_2 = 2q-A_1²` 与二阶递推 `B_{n+2} = -A_1B_{n+1} - qB_n` 归纳。 -/
theorem BQ_eq_neg_powerSum {f : k[X]} (hf : f.Monic) (hdeg : f.natDegree = 3)
    (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ)) (hk : ringChar k ≠ 2)
    {α β : ℂ} (hαβ : α * β = (Fintype.card k : ℂ))
    (hsum : α + β = -(AQ (chiResC f) 1)) :
    ∀ r : ℕ, 1 ≤ r → BQ (chiResC f) r = -(α ^ r + β ^ r) := by
  have hχ1 : chiResC f 1 = 1 := chiResC_one f
  have hχmul : ∀ P Q : k[X], chiResC f (P * Q) = chiResC f P * chiResC f Q :=
    fun P Q => chiResC_mul f P Q (by rw [hdeg]; norm_num)
  have hA3 : ∀ n : ℕ, 3 ≤ n → AQ (chiResC f) n = 0 :=
    fun n hn => AQ_eq_zero_of_cubic hf hdeg hk n hn
  -- 强归纳：`r=1,2` 为初值，`r=n+2` 用二阶递推
  have hmain : ∀ r : ℕ, 1 ≤ r → BQ (chiResC f) r = -(α ^ r + β ^ r) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
        intro hr
        rcases r with _ | _ | _ | n
        · omega
        · -- r = 1
          rw [BQ_gen_one hχ1 hχmul]
          rw [show α ^ 1 + β ^ 1 = -(AQ (chiResC f) 1) by simpa using hsum]
          ring
        · -- r = 2
          rw [BQ_gen_two hχ1 hχmul, h2]
          rw [show α ^ 2 + β ^ 2 = (α + β) ^ 2 - 2 * (α * β) by ring, hsum, hαβ]
          ring
        · -- r = n + 3
          have h1 := ih (n + 2) (by omega) (by omega)
          have h0 := ih (n + 1) (by omega) (by omega)
          have hstep : -(α ^ (n + 3) + β ^ (n + 3))
              = AQ (chiResC f) 1 * (α ^ (n + 2) + β ^ (n + 2))
                + (Fintype.card k : ℂ) * (α ^ (n + 1) + β ^ (n + 1)) := by
            have hkey : α ^ (n + 3) + β ^ (n + 3)
                = (α + β) * (α ^ (n + 2) + β ^ (n + 2))
                  - α * β * (α ^ (n + 1) + β ^ (n + 1)) := by
              ring
            calc -(α ^ (n + 3) + β ^ (n + 3))
                = -((α + β) * (α ^ (n + 2) + β ^ (n + 2))
                    - α * β * (α ^ (n + 1) + β ^ (n + 1))) := by rw [hkey]
              _ = AQ (chiResC f) 1 * (α ^ (n + 2) + β ^ (n + 2))
                    + (Fintype.card k : ℂ) * (α ^ (n + 1) + β ^ (n + 1)) := by
                    rw [hsum, hαβ]
                    ring
          rw [BQ_gen_recurrence hχ1 hχmul hA3 (n + 1) (by omega), h2, h1, h0, hstep]
          ring
  exact hmain

/-- **整塔一致点数界 ⇒ 尖锐根模长**（混合三次）：
若 `α+β=-A_1`、`αβ=q`，且 Euler 系数满足对 `r` 一致的
`‖B_r‖ ≤ C·(√q)^r`，则分子零点满足 `‖u‖²=q⁻¹`。 -/
theorem Lmixed_root_normSq_of_tower_bound {f : k[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 3) (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ))
    (hk : ringChar k ≠ 2) {z : ℤ} (hz : AQ (chiResC f) 1 = (z : ℂ))
    {C : ℝ} (hC : 0 ≤ C) {α β : ℂ}
    (hαβ : α * β = (Fintype.card k : ℂ)) (hsum : α + β = -(z : ℂ))
    (hbound : ∀ r : ℕ, 1 ≤ r →
      ‖BQ (chiResC f) r‖ ≤ C * (Real.sqrt (Fintype.card k : ℝ)) ^ r)
    {u : ℂ} (hu : LmixedPoly f u = 0) : ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hq : (0 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum'' : α + β = ((-(z : ℝ)) : ℂ) := by
    rw [hsum]
    push_cast
    ring
  have hsum_az : α + β = -(AQ (chiResC f) 1) := by
    rw [hz]
    exact hsum
  have hps : ∀ r : ℕ, 1 ≤ r →
      ‖α ^ r + β ^ r‖ ≤ C * (Real.sqrt (Fintype.card k : ℝ)) ^ r := by
    intro r hr
    have h := hbound r hr
    rw [BQ_eq_neg_powerSum hf hdeg h2 hk hαβ hsum_az r hr, norm_neg] at h
    exact h
  have hu' : familyL (Fintype.card k : ℝ) (-(z : ℝ)) u = 0 := by
    rw [show familyL (Fintype.card k : ℝ) (-(z : ℝ)) u = LmixedPoly f u by
      unfold familyL LmixedPoly
      rw [hz]
      push_cast
      ring]
    exact hu
  exact familyL_root_normSq_of_uniform_powerSum hq hC hαβ hsum'' hps u hu'

/-- **整塔一致点数界 ⇒ 临界线**（混合三次）。 -/
theorem Lmixed_critical_line_of_tower_bound {f : k[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 3) (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ))
    (hk : ringChar k ≠ 2) {z : ℤ} (hz : AQ (chiResC f) 1 = (z : ℂ))
    {C : ℝ} (hC : 0 ≤ C) {α β : ℂ}
    (hαβ : α * β = (Fintype.card k : ℂ)) (hsum : α + β = -(z : ℂ))
    (hbound : ∀ r : ℕ, 1 ≤ r →
      ‖BQ (chiResC f) r‖ ≤ C * (Real.sqrt (Fintype.card k : ℝ)) ^ r)
    {u s : ℂ} (hu : LmixedPoly f u = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have hq : (1 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hsum'' : α + β = ((-(z : ℝ)) : ℂ) := by
    rw [hsum]
    push_cast
    ring
  have hsum_az : α + β = -(AQ (chiResC f) 1) := by
    rw [hz]
    exact hsum
  have hps : ∀ r : ℕ, 1 ≤ r →
      ‖α ^ r + β ^ r‖ ≤ C * (Real.sqrt (Fintype.card k : ℝ)) ^ r := by
    intro r hr
    have h := hbound r hr
    rw [BQ_eq_neg_powerSum hf hdeg h2 hk hαβ hsum_az r hr, norm_neg] at h
    exact h
  have hu' : familyL (Fintype.card k : ℝ) (-(z : ℝ)) u = 0 := by
    rw [show familyL (Fintype.card k : ℝ) (-(z : ℝ)) u = LmixedPoly f u by
      unfold familyL LmixedPoly
      rw [hz]
      push_cast
      ring]
    exact hu
  exact familyL_critical_line_of_uniform_powerSum hq hC hαβ hsum'' hps hu' hs

end MixedClosed

end FormalDerivativeRiemann
