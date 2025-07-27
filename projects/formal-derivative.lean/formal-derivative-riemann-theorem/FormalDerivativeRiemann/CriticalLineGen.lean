import FormalDerivativeRiemann.InverseRootBound
import FormalDerivativeRiemann.BombieriTower
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 临界线总装（一般亏格，条件形式）

`InverseRootBound` 已给出每个逆根 `‖α‖ ≤ √q`（Bombieri + Newton 恒等式）。
本文件补上“另一半”的装配：只需逆根乘积的下界

`(√q)^{2g} ≤ ‖∏_α α‖`

（由首项系数 `|A_{2g}| = q^g` 经 Vieta 给出，即块 B），即可推出

* 每个逆根 `‖α‖ = √q`（`norm_alphaFam_eq_sqrt_of_prod`）；
* `L_D` 的每个复零点满足 `‖u‖² = q⁻¹`（`LPoly_root_normSq_eq`）；
* 写作 `u = q^{-s}` 时 `Re s = 1/2`（`LPoly_critical_line`）。

即：**一般函数域（超椭圆族）的 Riemann 假设只剩 `|A_{2g}| = q^g` 一个输入。**
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p m : ℕ} [Fact p.Prime] [CharP F p]

/-! ## 乘积与模长 -/

theorem norm_multiset_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]

/-- `Fin` 索引的模长乘积等于逆根乘积的模长。 -/
theorem prod_norm_alphaFam (f : F[X]) (d : ℕ) :
    (∏ i : Fin (RPoly f d).roots.toList.length, ‖alphaFam f d i‖)
      = ‖(RPoly f d).roots.prod‖ := by
  rw [norm_multiset_prod]
  rw [← List.prod_ofFn]
  rw [show (fun i : Fin (RPoly f d).roots.toList.length => ‖alphaFam f d i‖)
      = norm ∘ fun i : Fin (RPoly f d).roots.toList.length => (RPoly f d).roots.toList.get i
      from rfl,
    ← List.map_ofFn, List.ofFn_get]
  conv_rhs => rw [← Multiset.coe_toList (s := (RPoly f d).roots)]
  rw [Multiset.map_coe]
  simp

/-! ## 几何引理：逐项 `≤ C` 且乘积 `≥ C^m` ⇒ 每项 `= C` -/

theorem prod_le_pow_card_real {ι : Type*} {c : ι → ℝ} {C : ℝ} (h0 : ∀ i, 0 ≤ c i) (hC : 0 ≤ C) :
    ∀ (s : Finset ι), (∀ i ∈ s, c i ≤ C) → (∏ i ∈ s, c i) ≤ C ^ s.card := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro hs
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have h1 : c a ≤ C := hs a (Finset.mem_insert_self a s)
    have h2 : (∏ i ∈ s, c i) ≤ C ^ s.card := ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
    calc c a * ∏ i ∈ s, c i ≤ C * C ^ s.card :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => h0 i) hC
      _ = C ^ s.card * C := by ring

theorem eq_of_prod_eq_pow_of_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ι → ℝ} {C : ℝ} (h0 : ∀ i, 0 ≤ c i) (hC : 0 < C)
    (hle : ∀ i, c i ≤ C) (hprod : C ^ Fintype.card ι ≤ ∏ i, c i) :
    ∀ i, c i = C := by
  classical
  intro j
  set m := Fintype.card ι with hm
  have hmpos : 0 < m := Fintype.card_pos
  have herase : (Finset.univ.erase j).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
  have hsplit : (∏ i, c i) = c j * ∏ i ∈ Finset.univ.erase j, c i :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  have hupper : (∏ i ∈ Finset.univ.erase j, c i) ≤ C ^ (m - 1) := by
    have h := prod_le_pow_card_real h0 hC.le (Finset.univ.erase j) fun i _ => hle i
    rwa [herase] at h
  have hkey : C * C ^ (m - 1) ≤ c j * C ^ (m - 1) := by
    calc C * C ^ (m - 1) = C ^ (m - 1) * C := by ring
      _ = C ^ m := by rw [← pow_succ, Nat.sub_add_cancel hmpos]
      _ ≤ c j * ∏ i ∈ Finset.univ.erase j, c i := by rw [hsplit] at hprod; exact hprod
      _ ≤ c j * C ^ (m - 1) := mul_le_mul_of_nonneg_left hupper (h0 j)
  have hpos : 0 < C ^ (m - 1) := pow_pos hC _
  have hge : C ≤ c j := le_of_mul_le_mul_right hkey hpos
  exact le_antisymm (hle j) hge

/-! ## 逆根模长：由乘积下界得到等号 -/

theorem norm_alphaFam_eq_sqrt_of_prod {f : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : f.Monic)
    (hfdeg : f.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g)
    (hcardF : Fintype.card F = p ^ m) (hq : 2 * g + 2 ≤ Fintype.card F)
    (hprod : (Real.sqrt (Fintype.card F)) ^ (2 * g) ≤ ‖(RPoly f d).roots.prod‖) :
    ∀ i, ‖alphaFam f d i‖ = Real.sqrt (Fintype.card F) := by
  have hd1 : 1 ≤ d := by omega
  have hb := norm_alphaFam_le_sqrt hp2 hD hfdeg hdg hg hcardF hq
  have hcardPos : 0 < (RPoly f d).roots.toList.length := by
    rw [Multiset.length_toList, card_roots_RPoly hd1, hdg]
    omega
  haveI : Nonempty (Fin (RPoly f d).roots.toList.length) := ⟨⟨0, hcardPos⟩⟩
  have hcard : Fintype.card (Fin (RPoly f d).roots.toList.length) = 2 * g := by
    rw [Fintype.card_fin, Multiset.length_toList, card_roots_RPoly hd1]
    omega
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsq : (0 : ℝ) < Real.sqrt (Fintype.card F) := Real.sqrt_pos.mpr hqpos
  refine eq_of_prod_eq_pow_of_le (c := fun i => ‖alphaFam f d i‖)
    (C := Real.sqrt (Fintype.card F)) (fun i => norm_nonneg _) hsq hb ?_
  rw [hcard, prod_norm_alphaFam]
  exact hprod

/-! ## 零点：`‖u‖² = q⁻¹` 与临界线 -/

/-- 逆根乘积的模长即 `|A_{d−1}|`（Vieta + `‖(−1)^k‖ = 1`）。 -/
theorem norm_roots_prod_eq {f : F[X]} {d : ℕ} (hd1 : 1 ≤ d) :
    ‖(RPoly f d).roots.prod‖ = ‖AQ (chiResC f) (d - 1)‖ := by
  rw [roots_prod_eq hd1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

theorem LPoly_root_normSq_eq {f : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : f.Monic)
    (hfdeg : f.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g)
    (hcardF : Fintype.card F = p ^ m) (hq : 2 * g + 2 ≤ Fintype.card F)
    (hprod : (Real.sqrt (Fintype.card F)) ^ (2 * g) ≤ ‖(RPoly f d).roots.prod‖)
    {u : ℂ} (hu : (LPoly f d).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  have hd1 : 1 ≤ d := by omega
  have hb := norm_alphaFam_eq_sqrt_of_prod hp2 hD hfdeg hdg hg hcardF hq hprod
  rw [LPoly_eval_eq_prod hd1] at hu
  obtain ⟨a, ha, hx0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hu)
  obtain ⟨i, hi⟩ := List.get_of_mem (Multiset.mem_toList.mpr ha)
  have haq : ‖a‖ = Real.sqrt (Fintype.card F) := by
    rw [← hi]
    exact hb i
  have hne : a ≠ 0 := by
    intro h
    rw [h, zero_mul, sub_zero] at hx0
    exact one_ne_zero hx0
  have hmul : a * u = 1 := by linear_combination -hx0
  have hu' : u = a⁻¹ := (inv_eq_of_mul_eq_one_right hmul).symm
  have hqpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [hu', norm_inv, haq, inv_pow, Real.sq_sqrt hqpos.le]

/-- **临界线（一般亏格，条件形式）**：若 `u = q^{-s}` 是 `L_D` 的零点，
则 `Re s = 1/2`。 -/
theorem LPoly_critical_line {f : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : f.Monic)
    (hfdeg : f.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g)
    (hcardF : Fintype.card F = p ^ m) (hq : 2 * g + 2 ≤ Fintype.card F)
    (hprod : (Real.sqrt (Fintype.card F)) ^ (2 * g) ≤ ‖(RPoly f d).roots.prod‖)
    {u s : ℂ} (hu : (LPoly f d).eval u = 0)
    (hs : u = (Fintype.card F : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  exact critical_line_of_root_normSq hq1
    (LPoly_root_normSq_eq hp2 hD hfdeg hdg hg hcardF hq hprod hu) hs

/-- **临界线（一般亏格，条件形式，以首项系数表述）**：若 `|A_{2g}| ≥ q^g`，
则 `L_D` 的每个零点写作 `u = q^{-s}` 时 `Re s = 1/2`。 -/
theorem LPoly_critical_line_of_AQ {f : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : f.Monic)
    (hfdeg : f.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g)
    (hcardF : Fintype.card F = p ^ m) (hq : 2 * g + 2 ≤ Fintype.card F)
    (hA : (Real.sqrt (Fintype.card F)) ^ (2 * g) ≤ ‖AQ (chiResC f) (d - 1)‖)
    {u s : ℂ} (hu : (LPoly f d).eval u = 0)
    (hs : u = (Fintype.card F : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have hd1 : 1 ≤ d := by omega
  refine LPoly_critical_line hp2 hD hfdeg hdg hg hcardF hq ?_ hu hs
  rwa [norm_roots_prod_eq hd1]

end FormalDerivativeRiemann
