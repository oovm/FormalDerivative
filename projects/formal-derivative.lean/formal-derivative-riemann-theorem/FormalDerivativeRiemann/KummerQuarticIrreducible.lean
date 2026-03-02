import FormalDerivativeRiemann.KummerQuarticBaseChange
import FormalDerivativeRiemann.GeneralCubicBaseChange
import FormalDerivativeRiemann.KummerSplitRHGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 不可约四次的首项系数与条件 RH（逻辑块 S7d）

* `splits_quartic_map`：首一不可约四次 `f` 在四次扩张 `K`（`#K = q⁴`）上分裂；
* `exists_roots_quartic`：存在互异 `a : Fin 4 → K` 使
  `f.map (algebraMap k K) = ∏ i, (X − C (a i))`；
* `norm_AQ_three_quartic_irreducible`：任意首一不可约四次 `D` 的
  **`‖A_3‖ = q^{3/2}`**（S7c-2 代入分裂证书）；
* `LpolyGenR_root_normSq_of_quartic_upper`：任意首一四次、给定首项系数
  `‖A_3‖ = q^{3/2}` 与逐根上界 ⇒ 零点 `‖u‖² = q⁻¹`；
* `LpolyGenR_root_normSq_quartic_of_split_cert`：给定分裂证书的四次
  **条件 RH**（唯一剩余输入：逐根上界 `‖α‖ ≤ √q`）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

section Splitting

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-- 首一不可约四次 `f` 在四次扩张 `K` 上分裂。 -/
theorem splits_quartic_map (hcard : Fintype.card K = Fintype.card k ^ 4)
    {f : k[X]} (hf : f.Monic) (hirr : Irreducible f) (hdeg : f.natDegree = 4) :
    (f.map (algebraMap k K)).Splits := by
  classical
  have hdvd : f ∣ (X : k[X]) ^ Fintype.card K - X := by
    have h1 : Nat.card k ^ 4 = Fintype.card K := by
      rw [Nat.card_eq_fintype_card, hcard]
    have h2 : f ∣ (X : k[X]) ^ (Nat.card k ^ 4) - X :=
      hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (by rw [hdeg])
    rwa [h1] at h2
  have hnd : ((X : K[X]) ^ Fintype.card K - X) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero (R := K) Fintype.one_lt_card
  refine (splits_X_pow_card_sub_X_map (k := k) (K := K)).of_dvd ?_ ?_
  · have e : map (algebraMap k K) ((X : k[X]) ^ Fintype.card K - X)
        = (X : K[X]) ^ Fintype.card K - X := by simp
    rw [e]; exact hnd
  · have h := map_dvd (algebraMap k K) hdvd
    simpa [map_sub, map_pow] using h

/-- 首一不可约四次 `f` 在四次扩张 `K` 上分解为互异线性因子（`Fin 4` 形式）。 -/
theorem exists_roots_quartic (hcard : Fintype.card K = Fintype.card k ^ 4)
    {f : k[X]} (hf : f.Monic) (hirr : Irreducible f) (hdeg : f.natDegree = 4) :
    ∃ a : Fin 4 → K, Function.Injective a ∧
      f.map (algebraMap k K) = ∏ i, (Polynomial.X - Polynomial.C (a i)) := by
  classical
  have hsplit : (f.map (algebraMap k K)).Splits :=
    splits_quartic_map hcard hf hirr hdeg
  have hsep : f.Separable := PerfectField.separable_of_irreducible hirr
  have hnod : (f.map (algebraMap k K)).roots.Nodup :=
    nodup_roots (Polynomial.Separable.map (f := algebraMap k K) hsep)
  have hcard4 : (f.map (algebraMap k K)).roots.card = 4 := by
    rw [← hsplit.natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (algebraMap k K).injective, hdeg]
  set s : Multiset K := (f.map (algebraMap k K)).roots with hs
  set t : Finset K := s.toFinset with ht
  have htval : t.val = s := by rw [ht, Multiset.toFinset_val, hnod.dedup]
  have htcard : t.card = 4 := by
    have h : t.card = s.card := congrArg Multiset.card htval
    rw [h, hcard4]
  -- 枚举 `t ≃ Fin 4`
  let e : t ≃ Fin 4 := Fintype.equivFinOfCardEq (α := t)
    (by rw [Fintype.card_coe, htcard])
  let a : Fin 4 → K := fun i => (e.symm i).1
  have ha : Function.Injective a := by
    intro i j hij
    have h1 : e.symm i = e.symm j := Subtype.ext hij
    exact e.symm.injective h1
  -- 乘积分解
  have hprod : f.map (algebraMap k K)
      = (s.map fun x => Polynomial.X - Polynomial.C x).prod := by
    rw [hs]
    exact hsplit.eq_prod_roots_of_monic (hf.map (algebraMap k K))
  have htoFinset : (s.map fun x => Polynomial.X - Polynomial.C x).prod
      = ∏ x ∈ t, (Polynomial.X - Polynomial.C x) := by
    rw [Finset.prod_eq_multiset_prod, htval]
  have hbij : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (a i)))
      = ∏ x ∈ t, (Polynomial.X - Polynomial.C x) := by
    refine Finset.prod_bij (fun i _ => a i) ?_ ?_ ?_ ?_
    · intro i _
      exact (e.symm i).2
    · intro i j _ _ hij
      exact ha hij
    · intro x hx
      refine ⟨e ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      show ((e.symm (e ⟨x, hx⟩) : ↥t) : K) = x
      rw [Equiv.symm_apply_apply]
    · intro i _
      rfl
  exact ⟨a, ha, by rw [hprod, htoFinset, ← hbij]⟩

end Splitting

/-- **不可约四次的首项系数**（常域扩张证书形式）：`‖A_3‖ = q^{3/2}`。 -/
theorem norm_AQ_three_quartic_irreducible (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p] [CharP K p]
    (hcard : Fintype.card K = Fintype.card k ^ 4)
    {D : k[X]} (hD : D.Monic) (hirr : Irreducible D) (hdeg : D.natDegree = 4)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) (hφ3 : φ.1 ^ 3 = 1) :
    ‖AQ (kummerRes φ.1 D) 3‖ = (Real.sqrt (Fintype.card k)) ^ 3 := by
  classical
  obtain ⟨a, ha, hfac⟩ := exists_roots_quartic (K := K) hcard hD hirr hdeg
  exact norm_AQ_three_of_base_change_quartic (K := K) hcard hD hdeg hφ1 hφ3 ha hfac

/-! ## 条件 RH：上界 + 首项系数 -/

/-- **四次 L 因子的 RH 装配**：逐根上界 + 首项系数 `‖A_3‖ = q^{3/2}`
⇒ 每个零点 `‖u‖² = q⁻¹`。 -/
theorem LpolyGenR_root_normSq_of_quartic_upper {φ : Xm k 3} (hφ1 : φ.1 ≠ 1)
    {D : k[X]} (hD : D.Monic)
    (hlead : ‖AQ (kummerRes φ.1 D) 3‖ = (Real.sqrt (Fintype.card k)) ^ 3)
    (hup : ∀ i, ‖alphaFamK φ D 4 i‖ ≤ Real.sqrt (Fintype.card k))
    {u : ℂ} (hu : (LpolyGenR φ D 4).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  classical
  have hr : 1 ≤ 4 := by norm_num
  have hqpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hlen : (RpolyK φ D 4).roots.toList.length = 3 := by
    rw [Multiset.length_toList, card_roots_RpolyK φ D hr]
  haveI : Nonempty (Fin (RpolyK φ D 4).roots.toList.length) :=
    ⟨⟨0, by rw [hlen]; norm_num⟩⟩
  have hcard : Fintype.card (Fin (RpolyK φ D 4).roots.toList.length) = 3 := by
    rw [Fintype.card_fin, hlen]
  have hprod : ∏ i, ‖alphaFamK φ D 4 i‖
      = (Real.sqrt (Fintype.card k)) ^
          Fintype.card (Fin (RpolyK φ D 4).roots.toList.length) := by
    rw [prod_norm_alphaFamK, norm_roots_prod_K φ D hr, hlead, hcard]
  refine normSq_eq_inv_of_split_prod hqpos (alphaFamK φ D 4) hup hprod ?_
  rw [← eval_eq_prod_alphaFamK φ D hr u]
  exact hu

/-- **四次 L 因子的条件 RH（分裂证书形式）**：若所有逆根 `‖α‖ ≤ √q`，
则每个零点 `‖u‖² = q⁻¹`（四次混合/不可约/分裂统一，首项系数由 S7c-2 提供）。 -/
theorem LpolyGenR_root_normSq_quartic_of_split_cert (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p] [CharP K p]
    (hcard : Fintype.card K = Fintype.card k ^ 4)
    {D : k[X]} (hD : D.Monic) (hdeg : D.natDegree = 4)
    {a : Fin 4 → K} (ha : Function.Injective a)
    (hfac : D.map (algebraMap k K) = ∏ i, (Polynomial.X - Polynomial.C (a i)))
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) (hφ3 : φ.1 ^ 3 = 1)
    (hup : ∀ i, ‖alphaFamK φ D 4 i‖ ≤ Real.sqrt (Fintype.card k))
    {u : ℂ} (hu : (LpolyGenR φ D 4).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ :=
  LpolyGenR_root_normSq_of_quartic_upper hφ1 hD
    (norm_AQ_three_of_base_change_quartic (K := K) hcard hD hdeg hφ1 hφ3 ha hfac)
    hup hu

end Kummer
end FormalDerivativeRiemann
