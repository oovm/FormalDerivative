import FormalDerivativeRiemann.DegreeLTSum
import FormalDerivativeRiemann.PolyQuadraticCharacter
import Mathlib.RingTheory.Polynomial.Resultant.Basic

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 偶数次模：由 `T = 0` 推出消失性与 `L(1) = 0`

设 `D ∈ F[X]` 首一、`deg D = d`（`d` 偶），`T := Σ_{deg r < d} η(res(r, D))`。
本文件把蓝图（第三十轮）的归约形式化：**只要 `T = 0`**，

* `resultant_add_mul_of_monic_even`：`res(r + D·h, D) = res(r, D)`（`d` 偶时
  结式的次数参数调整不带符号）；
* `AQ_chiResC_eq_zero_of_even`：Dirichlet 系数在 `n ≥ d` 处消失
  `A_n = q^{n-d}·T = 0`；
* `sum_AQ_eq_zero_of_even`：`L(1) = Σ_{n<d} A_n = T/(q-1) = 0`。

于是偶数次的全部分析输入收敛到唯一一条恒等式 `T = 0`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## 结式对第一个变量加 `D` 倍数的不变性 -/

/-- `d` 偶、`D` 首一时 `res(r + D·h, D) = res(r, D)`（`deg r < d`）。 -/
theorem resultant_add_mul_of_monic_even {D : F[X]} {d : ℕ} (hev : Even d)
    (hD : D.Monic) (hd : D.natDegree = d) {r h : F[X]} (hr : r.natDegree < d) :
    Polynomial.resultant (r + D * h) D = Polynomial.resultant r D := by
  by_cases hh : h = 0
  · rw [hh, mul_zero, add_zero]
  have hDne : D ≠ 0 := hD.ne_zero
  have hDh : (D * h).natDegree = d + h.natDegree := by
    rw [Polynomial.natDegree_mul hDne hh, hd]
  have hlt : r.natDegree < (D * h).natDegree := by
    rw [hDh]; omega
  have hfdeg : (r + D * h).natDegree = d + h.natDegree := by
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hDh]
  -- 同一放大次数参数下的加法不变性
  have hmain := Polynomial.resultant_add_mul_left (f := r) (g := D) (p := h)
    (m := d + h.natDegree) (n := d) (by omega) (by rw [hd])
  -- 第一个次数参数还原（`d` 偶、`D.coeff d = 1`）
  have hstep : Polynomial.resultant r D (d + h.natDegree) d
      = Polynomial.resultant r D r.natDegree d := by
    have hk : d + h.natDegree = r.natDegree + (d + h.natDegree - r.natDegree) :=
      (Nat.add_sub_cancel' (by omega)).symm
    rw [hk, Polynomial.resultant_add_left_deg (f := r) (g := D) (m := r.natDegree)
      (n := d) (k := d + h.natDegree - r.natDegree) (by omega)]
    have hc : D.coeff d = 1 := by
      rw [← hd]; exact hD.coeff_natDegree
    have hsign : ((-1 : F) ^ (d * (d + h.natDegree - r.natDegree))) = 1 := by
      obtain ⟨k, hk⟩ := hev
      exact Even.neg_one_pow ⟨k * (d + h.natDegree - r.natDegree), by rw [hk]; ring⟩
    rw [hc, one_pow, hsign]
    simp
  calc Polynomial.resultant (r + D * h) D
      = Polynomial.resultant (r + D * h) D (d + h.natDegree) d := by rw [hfdeg, hd]
    _ = Polynomial.resultant r D (d + h.natDegree) d := hmain
    _ = Polynomial.resultant r D r.natDegree d := hstep
    _ = Polynomial.resultant r D := by rw [hd]

/-! ## 消失性与 `L(1) = 0` -/

/-- **Dirichlet 系数在 `n ≥ d` 处消失**（由 `T = 0`）。 -/
theorem AQ_chiResC_eq_zero_of_even {p : ℕ} [Fact p.Prime] [CharP F p]
    {D : F[X]} {d : ℕ} (hev : Even d) (hD : D.Monic) (hd : D.natDegree = d) (hd0 : 0 < d)
    (hT : (∑ r : Polynomial.degreeLT F d, etaQ (F := F) (Polynomial.resultant r.1 D)) = 0)
    {n : ℕ} (hn : d ≤ n) : AQ (chiResC D) n = 0 := by
  classical
  rw [AQ_chiResC_eq]
  -- 首一 `n` 次多项式按 `(r, h)` 参数化
  rw [Fintype.sum_equiv (monicParamEquiv (F := F) hD hd hd0 hn)
    (fun f : {f : F[X] // f.Monic ∧ f.natDegree = n} =>
      (quadraticChar F (Polynomial.resultant f.1 D) : ℂ))
    (fun q : Polynomial.degreeLT F d × {h : F[X] // h.Monic ∧ h.natDegree = n - d} =>
      etaQ (F := F) (Polynomial.resultant q.1.1 D))]
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ r : Polynomial.degreeLT F d,
        (∑ h : {h : F[X] // h.Monic ∧ h.natDegree = n - d},
          etaQ (F := F) (Polynomial.resultant r.1 D))
        = (Fintype.card F : ℂ) ^ (n - d) * etaQ (F := F) (Polynomial.resultant r.1 D) := by
      intro r
      rw [Finset.sum_const, Finset.card_univ, card_monic_natDegree, nsmul_eq_mul, Nat.cast_pow]
    rw [Finset.sum_congr rfl (fun r _ => hinner r), ← Finset.mul_sum, hT, mul_zero]
  · -- 逐项：`f = r + D·h` 且 `res` 不变
    intro f
    have hD1 : D ≠ 1 := by
      rintro rfl
      rw [Polynomial.natDegree_one] at hd
      omega
    have hmem : f.1 %ₘ D ∈ Polynomial.degreeLT F d := Polynomial.mem_degreeLT.mpr (by
      rw [← hd, ← Polynomial.degree_eq_natDegree hD.ne_zero]
      exact Polynomial.degree_lt_degree (Polynomial.natDegree_modByMonic_lt f.1 hD hD1))
    have hr₀deg : (f.1 %ₘ D).natDegree < d := by
      have h := Polynomial.mem_degreeLT.mp hmem
      rcases eq_or_ne (f.1 %ₘ D) 0 with h0 | h0
      · rw [h0, Polynomial.natDegree_zero]; exact hd0
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr h
    have hdiv : f.1 %ₘ D + D * (f.1 /ₘ D) = f.1 := Polynomial.modByMonic_add_div f.1 D
    have hkey : Polynomial.resultant f.1 D = Polynomial.resultant (f.1 %ₘ D) D := by
      conv_lhs => rw [← hdiv]
      exact resultant_add_mul_of_monic_even hev hD hd hr₀deg
    show (quadraticChar F (Polynomial.resultant f.1 D) : ℂ)
      = etaQ (F := F) (Polynomial.resultant ((monicParamEquiv hD hd hd0 hn f).1.1) D)
    rw [hkey]
    rfl

/-- **`L(1) = 0`**（由 `T = 0`）：`Σ_{n<d} A_n = 0`。 -/
theorem sum_AQ_eq_zero_of_even {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp2 : p ≠ 2) {D : F[X]} {d : ℕ} (hd : D.natDegree = d) (hd0 : 0 < d) (hev : Even d)
    (hT : (∑ r : Polynomial.degreeLT F d, etaQ (F := F) (Polynomial.resultant r.1 D)) = 0) :
    (∑ n ∈ Finset.range d, AQ (chiResC D) n) = 0 := by
  have h := sum_degreeLT_resultant_eq_even (F := F) hp2 hd hd0 hev
  rw [hT] at h
  have hq : ((Fintype.card F : ℂ) - 1) ≠ 0 := by
    have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    intro hzero
    have h1 : (Fintype.card F : ℂ) = 1 := by linear_combination hzero
    have h1' : Fintype.card F = 1 := by exact_mod_cast h1
    omega
  exact (mul_eq_zero.mp h.symm).resolve_left hq

end FormalDerivativeRiemann
