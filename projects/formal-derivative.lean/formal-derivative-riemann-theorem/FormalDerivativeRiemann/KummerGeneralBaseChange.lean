import FormalDerivativeRiemann.KummerAQBaseChangeCore
import FormalDerivativeRiemann.KummerGeneralLeading
import FormalDerivativeRiemann.KummerTowerGen

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# 一般互素 Kummer 首项系数的基变换下降（逻辑块 S93）

`D` 在有限常域扩域 `K/k` 上分裂后，用 S92 的一般 Gauss 和公式得到
`K` 上的首项模长，再由 Newton 幂和比较下降回 `k`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- `φ∘N_{K/k}` 作为任意阶 `m` 的扭特征。 -/
noncomputable def kummerNormXmGen (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra k K] {m : ℕ} (φ : Xm k m) (hm0 : 0 < m) : Xm K m :=
  ⟨kummerNormCharUnit (k := k) (K := K) φ.1,
    kummerNormCharUnit_pow_gen φ.1 φ.2 hm0⟩

theorem kummerNormXmGen_val (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra k K] {m : ℕ} (φ : Xm k m) (hm0 : 0 < m) :
    (kummerNormXmGen (k := k) K φ hm0).1 = kummerNormCharUnit (k := k) (K := K) φ.1 := rfl

/-- **分裂扩域上的首项模长下降到任意底域**。 -/
theorem norm_AQ_leading_of_base_change_coprime (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Algebra k K] [CharP K p] {N m d : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card k ^ N)
    {D : k[X]} (hD : D.Monic) (hdeg : D.natDegree = d) (hd1 : 1 ≤ d)
    (hco : Nat.Coprime m d) (hm0 : 0 < m) {φ : Xm k m} (hφ1 : φ ≠ 1)
    {a : Fin d → K} (ha : Function.Injective a)
    (hDmap : D.map (algebraMap k K) = ∏ i, (Polynomial.X - Polynomial.C (a i))) :
    ‖AQ (kummerRes φ.1 D) (d - 1)‖ = (Real.sqrt (Fintype.card k)) ^ (d - 1) := by
  classical
  have hφ1val : φ.1 ≠ 1 := fun h => hφ1 (Subtype.ext h)
  have hφm : φ.1 ^ m = 1 := by simpa [kummerSubgroup] using φ.2
  have hψ1 : (kummerNormXmGen (k := k) K φ hm0).1 ≠ 1 :=
    kummerNormCharUnit_ne_one φ.1 hφ1val
  have hDKmonic : (D.map (algebraMap k K)).Monic := hD.map (algebraMap k K)
  have hDKdeg : (D.map (algebraMap k K)).natDegree = d := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap k K) (by
      rw [Polynomial.Monic.leadingCoeff hD]
      simp)]
    exact hdeg
  refine norm_AQ_leading_of_base_change_core K hcardK hD hdeg hd1
    (ψ := kummerNormXmGen (k := k) K φ hm0)
    (fun j => BQ_tower_eq_gen_kummer K hcardK φ.1 (j + 1) (D := D))
    (fun n hn => AQ_eq_zero_of_monic_of_coprime hφm hφ1val hco hD hdeg hd1 hn)
    (fun n hn => AQ_eq_zero_of_monic_of_coprime
      (show (kummerNormXmGen (k := k) K φ hm0).1 ^ m = 1 from
        (kummerNormXmGen (k := k) K φ hm0).2)
      hψ1 hco hDKmonic hDKdeg hd1 hn) ?_
  rw [hDmap]
  exact norm_AQ_leading_split_coprime
    (show (kummerNormXmGen (k := k) K φ hm0).1 ^ m = 1 from
      (kummerNormXmGen (k := k) K φ hm0).2)
    hψ1 hco hd1 ha

/-- 平方自由首一 `D` 在其分裂域上分解为互异线性因子（`Fin d` 形式）。 -/
theorem exists_roots_of_squarefree_coprime {D : k[X]} {d : ℕ} (hD : D.Monic)
    (hdeg : D.natDegree = d) (hsf : Squarefree D) :
    ∃ a : Fin d → Polynomial.SplittingField D, Function.Injective a ∧
      D.map (algebraMap k (Polynomial.SplittingField D))
        = ∏ i, (Polynomial.X - Polynomial.C (a i)) := by
  classical
  haveI : Fintype (Polynomial.SplittingField D) := Fintype.ofFinite _
  haveI : DecidableEq (Polynomial.SplittingField D) := Classical.decEq _
  have hdegK : (D.map (algebraMap k (Polynomial.SplittingField D))).natDegree = d := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap k _) (by
      rw [Polynomial.Monic.leadingCoeff hD]
      simp)]
    exact hdeg
  have hsplits : (D.map (algebraMap k (Polynomial.SplittingField D))).Splits :=
    Polynomial.SplittingField.splits D
  have hsepF : D.Separable := PerfectField.separable_iff_squarefree.mpr hsf
  have hsep : (D.map (algebraMap k (Polynomial.SplittingField D))).Separable := by
    rwa [Polynomial.separable_map]
  have hnodup : (D.map (algebraMap k (Polynomial.SplittingField D))).roots.Nodup :=
    Polynomial.nodup_roots hsep
  have hcard : (D.map (algebraMap k (Polynomial.SplittingField D))).roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, hdegK]
  let s : Multiset (Polynomial.SplittingField D) :=
    (D.map (algebraMap k (Polynomial.SplittingField D))).roots
  have hscard : s.card = d := hcard
  let t : Finset (Polynomial.SplittingField D) := s.toFinset
  have htval : t.val = s := by
    rw [show t.val = s.dedup by rfl, hnodup.dedup]
  have htcard : t.card = d := by
    have h := congrArg Multiset.card htval
    rwa [hscard] at h
  let e : t ≃ Fin d := Fintype.equivFinOfCardEq (α := t) (by rw [Fintype.card_coe, htcard])
  let a : Fin d → Polynomial.SplittingField D := fun i => (e.symm i).1
  have ha : Function.Injective a := by
    intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  have hprod : D.map (algebraMap k (Polynomial.SplittingField D))
      = (s.map fun x => Polynomial.X - Polynomial.C x).prod := by
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hD.map _) (by
      rw [hcard, hdegK])).symm
  have htoFinset : (s.map fun x => Polynomial.X - Polynomial.C x).prod
      = ∏ x ∈ t, (Polynomial.X - Polynomial.C x) := by
    rw [Finset.prod_eq_multiset_prod, htval]
  have hbij : (∏ i : Fin d, (Polynomial.X - Polynomial.C (a i)))
      = ∏ x ∈ t, (Polynomial.X - Polynomial.C x) := by
    refine Finset.prod_bij (fun i _ => a i) ?_ ?_ ?_ ?_
    · intro i _; exact (e.symm i).2
    · intro i j _ _ hij; exact ha hij
    · intro x hx
      refine ⟨e ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val (Equiv.symm_apply_apply e ⟨x, hx⟩)
    · intro i _; rfl
  exact ⟨a, ha, by rw [hprod, htoFinset, ← hbij]⟩

/-- **平方自由首一 `D` 的一般首项系数模长**。 -/
theorem norm_AQ_leading_of_squarefree_coprime (p : ℕ) [Fact p.Prime] [CharP k p]
    {D : k[X]} {d m : ℕ} (hD : D.Monic) (hdeg : D.natDegree = d) (hd1 : 1 ≤ d)
    (hco : Nat.Coprime m d) (hm0 : 0 < m) (hsf : Squarefree D)
    {φ : Xm k m} (hφ1 : φ ≠ 1) :
    ‖AQ (kummerRes φ.1 D) (d - 1)‖ = (Real.sqrt (Fintype.card k)) ^ (d - 1) := by
  let K := Polynomial.SplittingField D
  haveI : Fintype K := Fintype.ofFinite _
  haveI : DecidableEq K := Classical.decEq _
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  set N : ℕ := Module.finrank k K with hN
  haveI : NeZero N := ⟨Module.finrank_pos.ne'⟩
  have hcardK : Fintype.card K = Fintype.card k ^ N := Module.card_eq_pow_finrank
  obtain ⟨a, ha, hDmap⟩ := exists_roots_of_squarefree_coprime (k := k) hD hdeg hsf
  exact norm_AQ_leading_of_base_change_coprime K hcardK hD hdeg hd1 hco hm0 hφ1 ha hDmap

end Kummer
end FormalDerivativeRiemann
