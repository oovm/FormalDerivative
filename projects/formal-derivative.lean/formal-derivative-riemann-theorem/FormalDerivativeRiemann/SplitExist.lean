import FormalDerivativeRiemann.LeadingGeneral
import FormalDerivativeRiemann.InverseRootBound
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable

set_option maxHeartbeats 4000000
set_option autoImplicit false

/-!
# 分裂域存在性：一般首项系数无条件化

块 B₄ 的最后一块拼图。`LeadingGeneral.AQ_abs_of_split_extension` 需要一张
“分裂证书”：常域扩张 `K`（`#K = q^N`）与单射 `a : Fin d → K`，使
`D.map (F → K) = ∏(X − a_i)`。

本文件用 `Polynomial.SplittingField D` 构造这张证书：

* 若 `D` 平方自由（从而可分，`PerfectField.separable_iff_squarefree`），
  则 `SplittingField D` 上的根互异（`Polynomial.nodup_roots`）；
* 根集是大小为 `d` 的有限集，枚举为 `a : Fin d → K`，得到乘积分解；
* `N = [K : F]`（`Module.card_eq_pow_finrank`），故证书齐全。

于是 **`‖AQ (chiResC D) (d−1)‖ = q^g` 对平方自由的奇次首一 `D` 无条件成立**。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p m : ℕ} [Fact p.Prime] [CharP F p]

/-- **一般首项系数（无条件，平方自由情形）**：`D` 首一、平方自由、`deg D = 2g+1`，
则 `‖A_{2g}‖ = q^g`。 -/
theorem norm_AQ_leading_of_squarefree {D : F[X]} {d g : ℕ}
    (hp2 : p ≠ 2) (hD : D.Monic) (hd : D.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g)
    (hsf : Squarefree D) :
    ‖AQ (chiResC D) (d - 1)‖ = (Fintype.card F : ℝ) ^ g := by
  classical
  haveI : Fintype (Polynomial.SplittingField D) := Fintype.ofFinite _
  haveI : DecidableEq (Polynomial.SplittingField D) := Classical.decEq _
  -- `N = [K : F]`
  set N : ℕ := Module.finrank F (Polynomial.SplittingField D) with hN
  haveI : NeZero N := ⟨Module.finrank_pos.ne'⟩
  have hcardK : Fintype.card (Polynomial.SplittingField D) = Fintype.card F ^ N :=
    Module.card_eq_pow_finrank
  have hdegK : (D.map (algebraMap F (Polynomial.SplittingField D))).natDegree = d := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap F _) (by
      rw [Polynomial.Monic.leadingCoeff hD]; simp)]
    exact hd
  -- 分裂 + 可分 ⇒ 根互异
  have hsplits : (D.map (algebraMap F (Polynomial.SplittingField D))).Splits :=
    Polynomial.SplittingField.splits D
  have hsepF : D.Separable := PerfectField.separable_iff_squarefree.mpr hsf
  have hsep : (D.map (algebraMap F (Polynomial.SplittingField D))).Separable := by
    rwa [Polynomial.separable_map]
  have hnodup : (D.map (algebraMap F (Polynomial.SplittingField D))).roots.Nodup :=
    Polynomial.nodup_roots hsep
  have hcard : (D.map (algebraMap F (Polynomial.SplittingField D))).roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, hdegK]
  -- 根的有限集
  set s : Multiset (Polynomial.SplittingField D) :=
    (D.map (algebraMap F (Polynomial.SplittingField D))).roots with hs
  have hscard : s.card = d := by rw [hs, hcard]
  set t : Finset (Polynomial.SplittingField D) := s.toFinset with ht
  have htval : t.val = s := by rw [ht, Multiset.toFinset_val, hnodup.dedup]
  have htcard : t.card = d := by
    have : t.card = s.card := congrArg Multiset.card htval
    rw [this, hscard]
  -- 枚举 `a : Fin d → K`
  let e : t ≃ Fin d := Fintype.equivFinOfCardEq (α := t) (by rw [Fintype.card_coe, htcard])
  let a : Fin d → Polynomial.SplittingField D := fun i => (e.symm i).1
  have ha : Function.Injective a := by
    intro i j hij
    have h1 : e.symm i = e.symm j := Subtype.ext hij
    exact e.symm.injective h1
  -- 乘积分解
  have hprod : D.map (algebraMap F (Polynomial.SplittingField D))
      = (s.map fun x => Polynomial.X - Polynomial.C x).prod := by
    rw [hs]
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hD.map _) (by
      rw [hcard, hdegK])).symm
  have htoFinset : (s.map fun x => Polynomial.X - Polynomial.C x).prod
      = ∏ x ∈ t, (Polynomial.X - Polynomial.C x) := by
    rw [Finset.prod_eq_multiset_prod, htval]
  have hbij : (∏ i : Fin d, (Polynomial.X - Polynomial.C (a i)))
      = ∏ x ∈ t, (Polynomial.X - Polynomial.C x) := by
    refine Finset.prod_bij (fun i _ => a i) ?_ ?_ ?_ ?_
    · intro i _
      exact (e.symm i).2
    · intro i j _ _ hij
      exact ha hij
    · intro x hx
      refine ⟨e ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      show ((e.symm (e ⟨x, hx⟩) : ↥t) : Polynomial.SplittingField D) = x
      rw [Equiv.symm_apply_apply]
    · intro i _
      rfl
  have hDmap : D.map (algebraMap F (Polynomial.SplittingField D))
      = ∏ i, (Polynomial.X - Polynomial.C (a i)) := by
    rw [hprod, htoFinset, ← hbij]
  exact AQ_abs_of_split_extension (Polynomial.SplittingField D) hcardK hp2 hD hd hdg hg ha hDmap

end FormalDerivativeRiemann
