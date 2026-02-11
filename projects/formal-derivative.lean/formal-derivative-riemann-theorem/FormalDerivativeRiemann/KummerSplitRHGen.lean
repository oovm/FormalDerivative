import FormalDerivativeRiemann.KummerGenLSeries
import FormalDerivativeRiemann.KummerSplitLeadGen
import FormalDerivativeRiemann.InverseRootBound

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Kummer 扭 L 多项式的逆序多项式与 Vieta（逻辑块 S6g-1）

`LpolyGenR φ D r = Σ_{n<r} A_n X^n`（`A_0 = 1`）的逆序多项式
`RpolyK = (LpolyGenR).reflect (r−1)` 是首一 `r−1` 次多项式，其根就是逆根
`α`（`1 + A_1 u + … + A_{r−1} u^{r−1} = ∏(1 − α u)`）。

* `coeff_RpolyK`、`natDegree_RpolyK`、`monic_RpolyK`、`reverse_RpolyK`；
* `reverse_RpolyK_eq_prod`：`RpolyK.reverse = ∏_{α∈roots}(1 − C α X)`；
* `LpolyK_eval_eq_prod`：`LpolyGenR.eval u = ∏_{α∈roots}(1 − α u)`；
* `roots_prod_eq_K`：Vieta `∏_α α = (−1)^{r−1} A_{r−1}`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {m : ℕ}

/-- 逆序多项式：`RpolyK = reflect (r−1) L`。 -/
noncomputable def RpolyK (φ : Xm k m) (D : k[X]) (r : ℕ) : ℂ[X] :=
  (LpolyGenR φ D r).reflect (r - 1)

theorem coeff_RpolyK (φ : Xm k m) (D : k[X]) {r : ℕ} (hr : 1 ≤ r) {n : ℕ}
    (hn : n ≤ r - 1) :
    (RpolyK φ D r).coeff n = AQ (kummerRes φ.1 D) (r - 1 - n) := by
  have hlt : r - 1 - n < r := by omega
  rw [RpolyK, Polynomial.coeff_reflect, Polynomial.revAt_le hn, coeff_LpolyGenR,
    if_pos hlt]

theorem natDegree_RpolyK (φ : Xm k m) (D : k[X]) {r : ℕ} (hr : 1 ≤ r) :
    (RpolyK φ D r).natDegree = r - 1 := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [RpolyK, Polynomial.coeff_reflect, Polynomial.revAt_eq_self_of_lt hm,
      coeff_LpolyGenR, if_neg (by omega)]
  · refine Polynomial.le_natDegree_of_ne_zero
      (p := RpolyK φ D r)
      (n := r - 1) ?_
    rw [coeff_RpolyK φ D hr (le_refl (r - 1)),
      show r - 1 - (r - 1) = 0 from by omega,
      AQ_zero _ (kummerRes_one φ.1 D)]
    norm_num

theorem monic_RpolyK (φ : Xm k m) (D : k[X]) {r : ℕ} (hr : 1 ≤ r) :
    (RpolyK φ D r).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_RpolyK φ D hr,
    coeff_RpolyK φ D hr (le_refl (r - 1)),
    show r - 1 - (r - 1) = 0 from by omega,
    AQ_zero _ (kummerRes_one φ.1 D)]

theorem reverse_RpolyK (φ : Xm k m) (D : k[X]) {r : ℕ} (hr : 1 ≤ r) :
    (RpolyK φ D r).reverse = LpolyGenR φ D r := by
  rw [Polynomial.reverse, natDegree_RpolyK φ D hr, RpolyK, Polynomial.reflect_reflect]

/-- `RpolyK` 的根数恰为 `r−1`。 -/
theorem card_roots_RpolyK (φ : Xm k m) (D : k[X]) {r : ℕ} (hr : 1 ≤ r) :
    (RpolyK φ D r).roots.card = r - 1 := by
  rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _),
    natDegree_RpolyK φ D hr]

/-- `reverse (RpolyK) = ∏_{α∈roots}(1 − C α X)`。 -/
theorem reverse_RpolyK_eq_prod (φ : Xm k m) (D : k[X]) {r : ℕ} (hr : 1 ≤ r) :
    Polynomial.reverse (RpolyK φ D r)
      = ((RpolyK φ D r).roots.map fun a => 1 - Polynomial.C a * Polynomial.X).prod := by
  have hR : RpolyK φ D r
      = ((RpolyK φ D r).roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_RpolyK φ D hr)
      (by rw [card_roots_RpolyK φ D hr, natDegree_RpolyK φ D hr])).symm
  conv_lhs => rw [hR]
  rw [reverse_prod_X_sub_C]

/-- **逆根分解**：`L(u) = ∏_{α∈roots RpolyK}(1 − α u)`。 -/
theorem LpolyK_eval_eq_prod (φ : Xm k m) (D : k[X]) {r : ℕ} (hr : 1 ≤ r) (u : ℂ) :
    (LpolyGenR φ D r).eval u
      = ((RpolyK φ D r).roots.map fun a => 1 - a * u).prod := by
  rw [← reverse_RpolyK φ D hr, reverse_RpolyK_eq_prod φ D hr,
    Polynomial.eval_multiset_prod,
    Multiset.map_map,
    show (Polynomial.eval u ∘ fun a => 1 - Polynomial.C a * Polynomial.X)
        = fun a => 1 - a * u from by
      funext a
      simp]

/-- **Vieta 乘积公式**：`∏_α α = (−1)^{r−1} A_{r−1}`。 -/
theorem roots_prod_eq_K (φ : Xm k m) (D : k[X]) {r : ℕ} (hr : 1 ≤ r) :
    (RpolyK φ D r).roots.prod
      = (-1) ^ (r - 1) * AQ (kummerRes φ.1 D) (r - 1) := by
  have hR : RpolyK φ D r
      = ((RpolyK φ D r).roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_RpolyK φ D hr)
      (by rw [card_roots_RpolyK φ D hr, natDegree_RpolyK φ D hr])).symm
  have h0 : (RpolyK φ D r).eval 0 = AQ (kummerRes φ.1 D) (r - 1) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_RpolyK φ D hr (Nat.zero_le _),
      Nat.sub_zero]
  rw [hR, Polynomial.eval_multiset_prod, Multiset.map_map] at h0
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    zero_sub] at h0
  rw [Multiset.prod_map_neg, card_roots_RpolyK φ D hr] at h0
  have hsign : ((-1 : ℂ) ^ (r - 1)) * ((-1 : ℂ) ^ (r - 1)) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨r - 1, by ring⟩
  have h1 := congrArg (fun x : ℂ => (-1 : ℂ) ^ (r - 1) * x) h0
  simp only [← mul_assoc, hsign, one_mul] at h1
  exact h1

/-! ## 逆根模长与枚举 -/

/-- 逆根乘积的模长即 `|A_{r−1}|`。 -/
theorem norm_roots_prod_K (φ : Xm k m) (D : k[X]) {r : ℕ} (hr : 1 ≤ r) :
    ‖(RpolyK φ D r).roots.prod‖ = ‖AQ (kummerRes φ.1 D) (r - 1)‖ := by
  rw [roots_prod_eq_K φ D hr, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- `Fin` 索引的逆根族。 -/
noncomputable def alphaFamK (φ : Xm k m) (D : k[X]) (r : ℕ)
    (i : Fin (RpolyK φ D r).roots.toList.length) : ℂ :=
  (RpolyK φ D r).roots.toList.get i

/-- 枚举后的模长乘积等于逆根乘积。 -/
theorem prod_norm_alphaFamK (φ : Xm k m) (D : k[X]) (r : ℕ) :
    (∏ i : Fin (RpolyK φ D r).roots.toList.length, ‖alphaFamK φ D r i‖)
      = ‖(RpolyK φ D r).roots.prod‖ := by
  rw [norm_multiset_prod]
  rw [← List.prod_ofFn]
  rw [show (fun i : Fin (RpolyK φ D r).roots.toList.length => ‖alphaFamK φ D r i‖)
      = norm ∘ fun i : Fin (RpolyK φ D r).roots.toList.length =>
          (RpolyK φ D r).roots.toList.get i from rfl,
    ← List.map_ofFn, List.ofFn_get]
  conv_rhs => rw [← Multiset.coe_toList (s := (RpolyK φ D r).roots)]
  rw [Multiset.map_coe]
  simp

/-- 枚举后的逆根分解：`L(u) = ∏_i (1 − α_i u)`。 -/
theorem eval_eq_prod_alphaFamK (φ : Xm k m) (D : k[X]) {r : ℕ} (hr : 1 ≤ r) (u : ℂ) :
    (LpolyGenR φ D r).eval u
      = ∏ i : Fin (RpolyK φ D r).roots.toList.length, (1 - alphaFamK φ D r i * u) := by
  rw [LpolyK_eval_eq_prod φ D hr u]
  rw [← List.prod_ofFn]
  rw [show (fun i : Fin (RpolyK φ D r).roots.toList.length => (1 - alphaFamK φ D r i * u))
      = (fun a => 1 - a * u) ∘ fun i : Fin (RpolyK φ D r).roots.toList.length =>
          (RpolyK φ D r).roots.toList.get i from rfl,
    ← List.map_ofFn, List.ofFn_get]
  conv_lhs => rw [← Multiset.coe_toList (s := (RpolyK φ D r).roots)]
  rw [Multiset.map_coe]
  simp

/-! ## 分裂覆盖的条件 RH（上界 ⇒ 临界圆） -/

/-- **分裂 `d ≡ 1 (mod 3)` 覆盖的条件 RH**：若所有逆根满足 `‖α‖ ≤ √q`
（Bombieri/Stepanov 型输入），则 `L` 的每个零点 `‖u‖² = q⁻¹`。 -/
theorem LpolyGenR_root_normSq_of_split_upper {φ : Xm k 3} (hφ1 : φ.1 ≠ 1)
    (hφ3 : φ.1 ^ 3 = 1) {d : ℕ} (hd2 : 2 ≤ d) (hdmod : d % 3 = 1)
    {a : Fin d → k} (ha : Function.Injective a)
    (hup : ∀ i, ‖alphaFamK φ (∏ i, (Polynomial.X - Polynomial.C (a i))) d i‖
      ≤ Real.sqrt (Fintype.card k))
    {u : ℂ}
    (hu : (LpolyGenR φ (∏ i, (Polynomial.X - Polynomial.C (a i))) d).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  classical
  have hr : 1 ≤ d := by omega
  have hqpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hlen : (RpolyK φ (∏ i, (Polynomial.X - Polynomial.C (a i))) d).roots.toList.length
      = d - 1 := by
    rw [Multiset.length_toList, card_roots_RpolyK φ _ hr]
  haveI : Nonempty (Fin (RpolyK φ (∏ i, (Polynomial.X - Polynomial.C (a i))) d).roots.toList.length) :=
    ⟨⟨0, by rw [hlen]; omega⟩⟩
  have hcard : Fintype.card
      (Fin (RpolyK φ (∏ i, (Polynomial.X - Polynomial.C (a i))) d).roots.toList.length)
      = d - 1 := by
    rw [Fintype.card_fin, hlen]
  have hprod : ∏ i, ‖alphaFamK φ (∏ i, (Polynomial.X - Polynomial.C (a i))) d i‖
      = (Real.sqrt (Fintype.card k)) ^ Fintype.card
        (Fin (RpolyK φ (∏ i, (Polynomial.X - Polynomial.C (a i))) d).roots.toList.length) := by
    rw [prod_norm_alphaFamK, norm_roots_prod_K φ _ hr,
      norm_AQ_leading_split_cubic (φ := φ.1) hφ1 hφ3 hr hdmod ha, hcard]
  refine normSq_eq_inv_of_split_prod hqpos
    (alphaFamK φ (∏ i, (Polynomial.X - Polynomial.C (a i))) d) hup hprod ?_
  rw [← eval_eq_prod_alphaFamK φ _ hr u]
  exact hu

/-- **分裂覆盖的临界线（条件形式）**：`u = q^{-s}` 为 L 的零点时 `Re s = 1/2`。 -/
theorem LpolyGenR_critical_line_of_split_upper {φ : Xm k 3} (hφ1 : φ.1 ≠ 1)
    (hφ3 : φ.1 ^ 3 = 1) {d : ℕ} (hd2 : 2 ≤ d) (hdmod : d % 3 = 1)
    {a : Fin d → k} (ha : Function.Injective a)
    (hup : ∀ i, ‖alphaFamK φ (∏ i, (Polynomial.X - Polynomial.C (a i))) d i‖
      ≤ Real.sqrt (Fintype.card k))
    {u s : ℂ}
    (hu : (LpolyGenR φ (∏ i, (Polynomial.X - Polynomial.C (a i))) d).eval u = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (LpolyGenR_root_normSq_of_split_upper hφ1 hφ3 hd2 hdmod ha hup hu) hs

end Kummer
end FormalDerivativeRiemann

