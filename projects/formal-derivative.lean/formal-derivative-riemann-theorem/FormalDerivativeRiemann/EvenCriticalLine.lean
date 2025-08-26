import FormalDerivativeRiemann.CriticalLineGen
import FormalDerivativeRiemann.LeadingGeneralEven
import FormalDerivativeRiemann.EvenWitnessCRT

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 偶数次模的临界线（条件形式）

偶数次超椭圆模型 `y² = D`、`deg D = d = 2g+2`。与奇数次不同，
`L_D(u) = Σ_{n<d} A_n u^n` 在 `u = 1` 处必然有零点
（`L_D(1) = L(1) = 0`，见 `EvenWitnessCRT.sum_AQ_eq_zero_of_squarefree_even`），
因此正确的结论是：**除 `u = 1` 外的每个零点都满足 `‖u‖² = q⁻¹`**
（即 `L_D = (1 − u)·P_K`，`P_K` 是 zeta 函数的分子）。

等价的逆根读法：`L_D(u) = ∏_{α ∈ roots R_D}(1 − αu)`，逆根中恰有一个 `= 1`
（重数 1），其余 `d − 2 = 2g` 个逆根模长都是 `√q`。

本文件给出条件形式：只需上界输入

`∀ α ∈ (R_D).roots, ‖α‖ ≤ √q`

（偶数次的 Bombieri 上界，待 Stepanov 引理的偶数次版本），则

* `eval_one_LPoly`、`eval_one_RPoly`：`L_D(1) = R_D(1) = Σ_{n<d} A_n`；
* `norm_multiset_prod_le_pow_card`、`eq_of_multiset_prod_eq_pow_card`：多重集版大小引理；
* `norm_alphaFam_eq_sqrt_even`：去掉根 `1` 后其余逆根 `‖α‖ = √q`；
* `LPoly_root_normSq_eq_even`、`LPoly_critical_line_even`：`u ≠ 1` 的零点在临界线上。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p m : ℕ} [Fact p.Prime] [CharP F p]

/-! ## `L_D(1)` 与 `R_D(1)` -/

/-- `L_D(1) = Σ_{n<d} A_n`。 -/
theorem eval_one_LPoly (D : F[X]) {d : ℕ} (hd1 : 1 ≤ d) :
    (LPoly D d).eval 1 = ∑ n ∈ Finset.range d, AQ (chiResC D) n := by
  rw [Polynomial.eval_eq_sum_range' (p := LPoly D d) (n := d)
    (by have := natDegree_LPoly_le D d; omega) (1 : ℂ)]
  simp only [one_pow, mul_one]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [coeff_LPoly, if_pos hn]

/-- `R_D(1) = Σ_{n<d} A_n`（逆序不改变 `X = 1` 处的取值）。 -/
theorem eval_one_RPoly {D : F[X]} {d : ℕ} (hd1 : 1 ≤ d) :
    (RPoly D d).eval 1 = ∑ n ∈ Finset.range d, AQ (chiResC D) n := by
  rw [Polynomial.eval_eq_sum_range' (p := RPoly D d) (n := d)
    (by have := natDegree_RPoly (D := D) hd1; omega) (1 : ℂ)]
  simp only [one_pow, mul_one]
  refine Eq.trans (Finset.sum_congr rfl fun n hn => ?_) (Finset.sum_range_reflect _ d)
  rw [Finset.mem_range] at hn
  rw [coeff_RPoly hd1 (by omega)]

/-- **偶数次：`1` 是 `R_D` 的根**（`L(1) = 0` 的逆序读数）。 -/
theorem eval_one_RPoly_eq_zero {D : F[X]} {d : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hd0 : 0 < d) (hev : Even d) (hsf : Squarefree D) :
    (RPoly D d).eval 1 = 0 := by
  rw [eval_one_RPoly (by omega), sum_AQ_eq_zero_of_squarefree_even hp2 hD hd hd0 hev hsf]

/-! ## 多重集版的大小引理 -/

/-- 多重集：逐项 `‖a‖ ≤ C` ⇒ `‖∏ a‖ ≤ C ^ card`。 -/
theorem norm_multiset_prod_le_pow_card {s : Multiset ℂ} {C : ℝ}
    (h0 : ∀ a ∈ s, ‖a‖ ≤ C) (hC : 0 ≤ C) : ‖s.prod‖ ≤ C ^ s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h0 a (Multiset.mem_cons_self a t))
      (ih fun b hb => h0 b (Multiset.mem_cons_of_mem hb)) (norm_nonneg _) hC

/-- 多重集：逐项 `≤ C`、乘积模长 `= C^card`、`C > 0` ⇒ 每项 `= C`。 -/
theorem eq_of_multiset_prod_eq_pow_card {s : Multiset ℂ} {C : ℝ} (hC : 0 < C)
    (h0 : ∀ a ∈ s, ‖a‖ ≤ C) (hprod : ‖s.prod‖ = C ^ s.card) :
    ∀ a ∈ s, ‖a‖ = C := by
  intro a ha
  have hs : s = a ::ₘ s.erase a := (Multiset.cons_erase ha).symm
  have h0' : ∀ b ∈ s.erase a, ‖b‖ ≤ C := fun b hb => h0 b (Multiset.mem_of_mem_erase hb)
  have hle : ‖(s.erase a).prod‖ ≤ C ^ (s.erase a).card :=
    norm_multiset_prod_le_pow_card h0' hC.le
  have hsplit : ‖s.prod‖ = ‖a‖ * ‖(s.erase a).prod‖ := by
    conv_lhs => rw [hs]
    rw [Multiset.prod_cons, norm_mul]
  have hcard : s.card = (s.erase a).card + 1 := by
    conv_lhs => rw [hs]
    rw [Multiset.card_cons]
  rw [hsplit, hcard, pow_succ'] at hprod
  rcases lt_or_ge ‖a‖ C with hlt | hge
  · have h1 : ‖a‖ * ‖(s.erase a).prod‖ ≤ ‖a‖ * C ^ (s.erase a).card :=
      mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    have h2 : ‖a‖ * C ^ (s.erase a).card < C * C ^ (s.erase a).card :=
      mul_lt_mul_of_pos_right hlt (pow_pos hC _)
    exact absurd hprod (ne_of_lt (lt_of_le_of_lt h1 h2))
  · exact le_antisymm (h0 a ha) hge

/-! ## 去掉根 `1` 后的逆根模长 -/

/-- **偶数次：除一个根 `1` 外，其余逆根的模长都是 `√q`**（条件形式）。 -/
theorem norm_alphaFam_eq_sqrt_even {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 2) (hsf : Squarefree D)
    (hb : ∀ a ∈ (RPoly D d).roots, ‖a‖ ≤ Real.sqrt (Fintype.card F)) :
    ∀ a ∈ (RPoly D d).roots.erase 1, ‖a‖ = Real.sqrt (Fintype.card F) := by
  classical
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  have hev : Even d := ⟨g + 1, by omega⟩
  have hqpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hsq : (0 : ℝ) < Real.sqrt (Fintype.card F) := Real.sqrt_pos.mpr hqpos
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  set s : Multiset ℂ := (RPoly D d).roots with hs
  have hmonic : (RPoly D d).Monic := monic_RPoly hd1
  have hscard : s.card = d - 1 := by rw [hs]; exact card_roots_RPoly hd1
  have hroot : (1 : ℂ) ∈ s := by
    rw [hs, Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot.def]
    exact eval_one_RPoly_eq_zero hp2 hD hd hd0 hev hsf
  -- 全部逆根的乘积
  have hprod : ‖s.prod‖ = (Fintype.card F : ℝ) ^ g := by
    rw [hs, roots_prod_eq hd1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_AQ_leading_of_squarefree_even hp2 hD hd hdg hsf]
  -- 去掉一个根 `1`
  set t : Multiset ℂ := s.erase 1 with ht
  have hs_eq : s = 1 ::ₘ t := (Multiset.cons_erase hroot).symm
  have htcard : t.card = 2 * g := by
    have h1 : s.card = t.card + 1 := by rw [hs_eq, Multiset.card_cons]
    omega
  have htprod : ‖t.prod‖ = (Fintype.card F : ℝ) ^ g := by
    have h1 : s.prod = 1 * t.prod := by rw [hs_eq, Multiset.prod_cons]
    rw [← hprod, h1, one_mul]
  have htb : ∀ a ∈ t, ‖a‖ ≤ Real.sqrt (Fintype.card F) := by
    intro a ha
    exact hb a (by rw [hs]; exact Multiset.mem_of_mem_erase (ht ▸ ha))
  have hCpow : (Real.sqrt (Fintype.card F)) ^ (2 * g) = (Fintype.card F : ℝ) ^ g := by
    rw [pow_mul, Real.sq_sqrt hqpos.le]
  have hEq : ‖t.prod‖ = (Real.sqrt (Fintype.card F)) ^ t.card := by
    rw [htprod, htcard, hCpow]
  exact eq_of_multiset_prod_eq_pow_card hsq htb hEq

/-! ## 零点：`‖u‖² = q⁻¹` 与临界线 -/

/-- **偶数次零点的模长**（条件形式）：若 `u ≠ 1` 是 `L_D` 的零点，则 `‖u‖² = q⁻¹`。 -/
theorem LPoly_root_normSq_eq_even {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 2) (hsf : Squarefree D)
    (hb : ∀ a ∈ (RPoly D d).roots, ‖a‖ ≤ Real.sqrt (Fintype.card F))
    {u : ℂ} (hu : (LPoly D d).eval u = 0) (hu1 : u ≠ 1) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hqpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hsq : ∀ a ∈ (RPoly D d).roots.erase 1, ‖a‖ = Real.sqrt (Fintype.card F) :=
    norm_alphaFam_eq_sqrt_even hp2 hD hd hdg hsf hb
  rw [LPoly_eval_eq_prod hd1] at hu
  obtain ⟨a, ha, hx0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hu)
  have hne : a ≠ 0 := by
    intro h
    rw [h, zero_mul, sub_zero] at hx0
    exact one_ne_zero hx0
  have hmul : a * u = 1 := by linear_combination -hx0
  have hu' : u = a⁻¹ := (inv_eq_of_mul_eq_one_right hmul).symm
  have ha1 : a ≠ 1 := by
    intro h
    rw [h, one_mul] at hmul
    exact hu1 hmul
  have hat : a ∈ (RPoly D d).roots.erase 1 := (Multiset.mem_erase_of_ne ha1).mpr ha
  have haC : ‖a‖ = Real.sqrt (Fintype.card F) := hsq a hat
  rw [hu', norm_inv, haC, inv_pow, Real.sq_sqrt hqpos.le]

/-- **偶数次临界线**（条件形式）：若 `u ≠ 1` 是 `L_D` 的零点且 `u = q^{-s}`，
则 `Re s = 1/2`。 -/
theorem LPoly_critical_line_even {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 2) (hsf : Squarefree D)
    (hb : ∀ a ∈ (RPoly D d).roots, ‖a‖ ≤ Real.sqrt (Fintype.card F))
    {u s : ℂ} (hu : (LPoly D d).eval u = 0) (hu1 : u ≠ 1)
    (hs : u = (Fintype.card F : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  exact critical_line_of_root_normSq hq1
    (LPoly_root_normSq_eq_even hp2 hD hd hdg hsf hb hu hu1) hs

end FormalDerivativeRiemann
