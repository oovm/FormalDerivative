import FormalDerivativeRiemann.KummerSplitRHGen
import FormalDerivativeRiemann.PowerSumRootBound
import FormalDerivativeRiemann.PowerSumDet

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 幂和桥与分裂覆盖的根上界（逻辑块 S6h）

把超椭圆情形的"幂和 ⇒ 根上界"链推广到 Kummer 扭 L：

* `LpolyK_eq_prod`：`LpolyGenR = ∏_{α∈roots RpolyK}(1 − C α X)`；
* `LserGenR_eq_Lprod_roots`、`Pser_roots_eq_K`：
  `Pser(roots) = C card − X·BserK`（`L·P = m·L − uL′` 的唯一性）；
* `sum_pow_roots_K`：**Newton 恒等式** `Σ_α α^{j+1} = −BQ_{j+1}`；
* `norm_alphaFamK_le_sqrt_of_powerSum_bound`：
  `‖BQ_n‖ ≤ C(√q)^n` ⇒ 每个逆根 `‖α‖ ≤ √q`；
* `LpolyGenR_root_normSq_of_powerSum_bound_split`：分裂 `d ≡ 1 (mod 3)`
  覆盖的 RH 只差**幂和界**（Bombieri/Stepanov 的最后输入）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {m : ℕ}

/-- 多项式形式的逆根分解。 -/
theorem LpolyK_eq_prod (φ : Xm k m) (D : k[X]) {r : ℕ} (hr : 1 ≤ r) :
    LpolyGenR φ D r
      = ((RpolyK φ D r).roots.map fun a => 1 - Polynomial.C a * Polynomial.X).prod := by
  rw [← reverse_RpolyK φ D hr, reverse_RpolyK_eq_prod φ D hr]

/-- 幂级数形式的逆根分解。 -/
theorem LserGenR_eq_Lprod_roots (φ : Xm k m) (D : k[X]) {r : ℕ} (hr : 1 ≤ r) :
    LserGenR φ D r = Lprod (RpolyK φ D r).roots := by
  rw [LserGenR, LpolyK_eq_prod φ D hr, coe_prod_one_sub]

/-- **幂和级数的唯一性**：`Pser(roots) = C card − X·BserK`。 -/
theorem Pser_roots_eq_K (φ : Xm k m) (D : k[X]) (hD : 0 < D.natDegree) {r : ℕ}
    (hr : 1 ≤ r) (hvan : ∀ n : ℕ, r ≤ n → AQ (kummerRes φ.1 D) n = 0) :
    Pser (RpolyK φ D r).roots
      = PowerSeries.C ((RpolyK φ D r).roots.card : ℂ)
        - PowerSeries.X * BserK φ D := by
  have hL : LserGenR φ D r = Lprod (RpolyK φ D r).roots := LserGenR_eq_Lprod_roots φ D hr
  have hB : LserGenR φ D r * BserK φ D = d⁄dX (LserGenR φ D r) :=
    LserGenR_mul_BserK φ D hD hvan
  have h0 : PowerSeries.constantCoeff (LserGenR φ D r) = 1 :=
    constantCoeff_LserGenR φ D hr
  have h0' : PowerSeries.constantCoeff (LserGenR φ D r) ≠ 0 := by rw [h0]; norm_num
  have key : LserGenR φ D r * Pser (RpolyK φ D r).roots
      = LserGenR φ D r * (PowerSeries.C ((RpolyK φ D r).roots.card : ℂ)
          - PowerSeries.X * BserK φ D) := by
    rw [hL, Lprod_mul_Pser, ← hL]
    rw [show LserGenR φ D r * (PowerSeries.C ((RpolyK φ D r).roots.card : ℂ)
          - PowerSeries.X * BserK φ D)
        = PowerSeries.C ((RpolyK φ D r).roots.card : ℂ) * LserGenR φ D r
            - PowerSeries.X * (LserGenR φ D r * BserK φ D) by ring, hB]
  calc Pser (RpolyK φ D r).roots
      = (LserGenR φ D r)⁻¹ * (LserGenR φ D r * Pser (RpolyK φ D r).roots) := by
          rw [← mul_assoc, PowerSeries.inv_mul_cancel _ h0', one_mul]
    _ = (LserGenR φ D r)⁻¹
          * (LserGenR φ D r * (PowerSeries.C ((RpolyK φ D r).roots.card : ℂ)
            - PowerSeries.X * BserK φ D)) := by
          rw [key]
    _ = PowerSeries.C ((RpolyK φ D r).roots.card : ℂ)
          - PowerSeries.X * BserK φ D := by
          rw [← mul_assoc, PowerSeries.inv_mul_cancel _ h0', one_mul]

/-- **Newton 恒等式**：`Σ_{α∈roots} α^{j+1} = −BQ_{j+1}`。 -/
theorem sum_pow_roots_K (φ : Xm k m) (D : k[X]) (hD : 0 < D.natDegree) {r : ℕ}
    (hr : 1 ≤ r) (hvan : ∀ n : ℕ, r ≤ n → AQ (kummerRes φ.1 D) n = 0) (j : ℕ) :
    ((RpolyK φ D r).roots.map fun a => a ^ (j + 1)).sum
      = -BQ (kummerRes φ.1 D) (j + 1) := by
  have hP := Pser_roots_eq_K φ D hD hr hvan
  have h := congrArg (PowerSeries.coeff (j + 1)) hP
  rw [coeff_Pser] at h
  rw [map_sub, PowerSeries.coeff_C, if_neg (by omega), zero_sub,
    show PowerSeries.coeff (j + 1) (PowerSeries.X * BserK φ D)
        = BQ (kummerRes φ.1 D) (j + 1) from by
      rw [PowerSeries.coeff_succ_X_mul, BserK, PowerSeries.coeff_mk]] at h
  rw [h]

/-- 枚举后的幂和等于逆根幂和。 -/
theorem sum_pow_alphaFamK (φ : Xm k m) (D : k[X]) {r : ℕ} (j : ℕ) :
    (∑ i : Fin (RpolyK φ D r).roots.toList.length, (alphaFamK φ D r i) ^ (j + 1))
      = ((RpolyK φ D r).roots.map fun a => a ^ (j + 1)).sum := by
  rw [← List.sum_ofFn]
  rw [show (fun i : Fin (RpolyK φ D r).roots.toList.length =>
        (alphaFamK φ D r i) ^ (j + 1))
      = (fun a => a ^ (j + 1)) ∘ fun i : Fin (RpolyK φ D r).roots.toList.length =>
          (RpolyK φ D r).roots.toList.get i from rfl,
    ← List.map_ofFn, List.ofFn_get]
  conv_rhs => rw [← Multiset.coe_toList (s := (RpolyK φ D r).roots)]
  rw [Multiset.map_coe]
  simp

/-- **幂和界 ⇒ 根模长上界**（Kummer 扭 L 版）。 -/
theorem norm_alphaFamK_le_sqrt_of_powerSum_bound (φ : Xm k m) (D : k[X])
    (hD : 0 < D.natDegree) {r : ℕ} (hr : 1 ≤ r) (hr2 : 2 ≤ r)
    (hvan : ∀ n : ℕ, r ≤ n → AQ (kummerRes φ.1 D) n = 0)
    {C Q : ℝ} (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hB : ∀ n : ℕ, 1 ≤ n → ‖BQ (kummerRes φ.1 D) n‖ ≤ C * Real.sqrt Q ^ n) :
    ∀ i, ‖alphaFamK φ D r i‖ ≤ Real.sqrt Q := by
  classical
  have hlen : (RpolyK φ D r).roots.toList.length = r - 1 := by
    rw [Multiset.length_toList, card_roots_RpolyK φ D hr]
  haveI : Nonempty (Fin (RpolyK φ D r).roots.toList.length) :=
    ⟨⟨0, by rw [hlen]; omega⟩⟩
  have hS : ∀ n : ℕ, 1 ≤ n →
      ‖∑ i : Fin (RpolyK φ D r).roots.toList.length, (alphaFamK φ D r i) ^ n‖
        ≤ C * Real.sqrt Q ^ n := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [sum_pow_alphaFamK, sum_pow_roots_K φ D hD hr hvan j, norm_neg]
    exact hB (j + 1) (by omega)
  exact norm_le_sqrt_of_powerSum_bound hC hQ hS

/-- **分裂 `d ≡ 1 (mod 3)` 覆盖的 RH（幂和界形式）**：
若 `‖BQ_n‖ ≤ C(√q)^n`，则 L 的每个零点 `‖u‖² = q⁻¹`。 -/
theorem LpolyGenR_root_normSq_of_powerSum_bound_split {φ : Xm k 3} (hφ1 : φ.1 ≠ 1)
    (hφ3 : φ.1 ^ 3 = 1) {d : ℕ} (hd2 : 2 ≤ d) (hdmod : d % 3 = 1)
    {a : Fin d → k} (ha : Function.Injective a) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ n : ℕ, 1 ≤ n →
      ‖BQ (kummerRes φ.1 (∏ i, (Polynomial.X - Polynomial.C (a i)))) n‖
        ≤ C * (Real.sqrt (Fintype.card k)) ^ n)
    {u : ℂ}
    (hu : (LpolyGenR φ (∏ i, (Polynomial.X - Polynomial.C (a i))) d).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  classical
  have hr : 1 ≤ d := by omega
  have hqpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  -- 分裂模的 Euler 系数消失
  have hvan : ∀ n : ℕ, d ≤ n →
      AQ (kummerRes φ.1 (∏ i, (Polynomial.X - Polynomial.C (a i)))) n = 0 := by
    intro n hn
    set s : Finset k := Finset.univ.image a with hsdef
    have hcard : s.card = d := by
      rw [hsdef, Finset.card_image_of_injective _ ha, Finset.card_univ,
        Fintype.card_fin]
    have hD : (∏ i : Fin d, (Polynomial.X - Polynomial.C (a i)))
        = ∏ x ∈ s, (Polynomial.X - Polynomial.C x) := by
      rw [hsdef, Finset.prod_image (fun x _ y _ h => ha h)]
    have hne_s : s.Nonempty := ⟨a ⟨0, by omega⟩, by
      rw [hsdef]
      exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    have h := AQ_kummer_split_eq_zero (s := s) hne_s φ.1 hφ1 hD (hcard ▸ hn)
    change AQ (fun f => kummerChar φ.1
      (f.resultant (∏ i, (Polynomial.X - Polynomial.C (a i))))) n = 0
    simpa only [] using h
  refine LpolyGenR_root_normSq_of_split_upper hφ1 hφ3 hd2 hdmod ha ?_ hu
  intro i
  have hDdeg : (∏ i : Fin d, (Polynomial.X - Polynomial.C (a i))).natDegree = d := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ => Polynomial.X_sub_C_ne_zero (a i))]
    simp [Finset.card_univ, Fintype.card_fin]
  exact norm_alphaFamK_le_sqrt_of_powerSum_bound φ _
    (by rw [hDdeg]; omega) hr (by omega) hvan hC hqpos.le hB i

/-- **分裂覆盖的临界线（幂和界形式）**：`u = q^{-s}` 为 L 的零点时 `Re s = 1/2`。 -/
theorem LpolyGenR_critical_line_of_powerSum_bound_split {φ : Xm k 3}
    (hφ1 : φ.1 ≠ 1) (hφ3 : φ.1 ^ 3 = 1) {d : ℕ} (hd2 : 2 ≤ d)
    (hdmod : d % 3 = 1) {a : Fin d → k} (ha : Function.Injective a) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ n : ℕ, 1 ≤ n →
      ‖BQ (kummerRes φ.1 (∏ i, (Polynomial.X - Polynomial.C (a i)))) n‖
        ≤ C * (Real.sqrt (Fintype.card k)) ^ n)
    {u s : ℂ}
    (hu : (LpolyGenR φ (∏ i, (Polynomial.X - Polynomial.C (a i))) d).eval u = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (LpolyGenR_root_normSq_of_powerSum_bound_split hφ1 hφ3 hd2 hdmod ha hC hB hu) hs

end Kummer
end FormalDerivativeRiemann
