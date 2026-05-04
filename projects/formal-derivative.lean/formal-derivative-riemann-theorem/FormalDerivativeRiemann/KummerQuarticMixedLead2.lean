import FormalDerivativeRiemann.KummerQuarticMixedLead
import FormalDerivativeRiemann.GeneralCubicBaseChange
import FormalDerivativeRiemann.OddCharEuler

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 二次分裂与剩余混合四次的首项系数（逻辑块 S12）

* `splits_quadratic_map`、`exists_roots_quadratic`：首一不可约二次在二次扩张上分裂；
* `norm_AQ_three_quartic_linear_linear_quadratic`：`(X−c1)(X−c2)·g`（`g` 不可约二次）
  的首项系数 `‖A_3‖ = q^{3/2}`（`K = F_{q²}`，`N = 2`）；
* `norm_AQ_three_quartic_quadratic_quadratic`：`g1·g2`（两个互异不可约二次）
  的首项系数（根不相交用最小多项式论证）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

section QuadSplitting

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-- 首一不可约二次 `f` 在二次扩张 `K` 上分裂。 -/
theorem splits_quadratic_map (hcard : Fintype.card K = Fintype.card k ^ 2)
    {f : k[X]} (hf : f.Monic) (hirr : Irreducible f) (hdeg : f.natDegree = 2) :
    (f.map (algebraMap k K)).Splits := by
  classical
  have hdvd : f ∣ (X : k[X]) ^ Fintype.card K - X := by
    have h1 : Nat.card k ^ 2 = Fintype.card K := by
      rw [Nat.card_eq_fintype_card, hcard]
    have h2 : f ∣ (X : k[X]) ^ (Nat.card k ^ 2) - X :=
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

/-- 首一不可约二次 `f` 在二次扩张 `K` 上有两个互异根且完全分解。 -/
theorem exists_roots_quadratic (hcard : Fintype.card K = Fintype.card k ^ 2)
    {f : k[X]} (hf : f.Monic) (hirr : Irreducible f) (hdeg : f.natDegree = 2) :
    ∃ a b : K, a ≠ b ∧ f.map (algebraMap k K) = (X - C a) * (X - C b) := by
  classical
  have hsplit : (f.map (algebraMap k K)).Splits := splits_quadratic_map hcard hf hirr hdeg
  have hsep : f.Separable := PerfectField.separable_of_irreducible hirr
  have hnod : (f.map (algebraMap k K)).roots.Nodup :=
    nodup_roots (Polynomial.Separable.map (f := algebraMap k K) hsep)
  have hcard2 : (f.map (algebraMap k K)).roots.card = 2 := by
    rw [← hsplit.natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (algebraMap k K).injective, hdeg]
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hcard2
  have hfac : f.map (algebraMap k K) = (X - C a) * (X - C b) := by
    rw [hsplit.eq_prod_roots_of_monic (hf.map (algebraMap k K)), hab]
    simp [Multiset.map_cons, Multiset.prod_cons, mul_assoc]
  have hnd' : ({a, b} : Multiset K).Nodup := by rw [← hab]; exact hnod
  have ha : a ∉ ({b} : Multiset K) := (Multiset.nodup_cons.mp hnd').1
  refine ⟨a, b, ?_, hfac⟩
  intro h
  exact ha (by rw [h]; simp)

end QuadSplitting

/-- **`(1,1,2)` 型四次的首项系数**：`D = (X−c1)(X−c2)·g`。 -/
theorem norm_AQ_three_quartic_linear_linear_quadratic (p : ℕ) [Fact p.Prime] [CharP k p]
    {D g : k[X]} {c1 c2 : k}
    (hD : D = (Polynomial.X - Polynomial.C c1) * (Polynomial.X - Polynomial.C c2) * g)
    (hg : g.Monic) (hgirr : Irreducible g) (hgdeg : g.natDegree = 2)
    (hc12 : c1 ≠ c2) (hg1 : g.eval c1 ≠ 0) (hg2 : g.eval c2 ≠ 0)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) (hφ3 : φ.1 ^ 3 = 1) :
    ‖AQ (kummerRes φ.1 D) 3‖ = (Real.sqrt (Fintype.card k)) ^ 3 := by
  classical
  have hg0 : g ≠ 0 := hg.ne_zero
  have hDmonic : D.Monic := by
    rw [hD]
    exact ((Polynomial.monic_X_sub_C c1).mul (Polynomial.monic_X_sub_C c2)).mul hg
  have hX1 : (Polynomial.X - Polynomial.C c1 : k[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero c1
  have hX2 : (Polynomial.X - Polynomial.C c2 : k[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero c2
  have hdegD : D.natDegree = 4 := by
    rw [hD, Polynomial.natDegree_mul (mul_ne_zero hX1 hX2) hg0,
      Polynomial.natDegree_mul hX1 hX2]
    simp [Polynomial.natDegree_X_sub_C, hgdeg]
  -- 二次扩张
  let K := FiniteField.Extension k p 2
  haveI : NeZero (2 : ℕ) := ⟨by norm_num⟩
  have hcardK : Fintype.card K = Fintype.card k ^ 2 := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := k) p 2,
      ← Nat.card_eq_fintype_card]
  obtain ⟨a0, b0, hab, hfac⟩ := exists_roots_quadratic (K := K) hcardK hg hgirr hgdeg
  let a : Fin 4 → K := ![algebraMap k K c1, algebraMap k K c2, a0, b0]
  have ha0root : (g.map (algebraMap k K)).eval a0 = 0 := by
    rw [hfac]; simp
  have hb0root : (g.map (algebraMap k K)).eval b0 = 0 := by
    rw [hfac]; simp
  have hc1a0 : algebraMap k K c1 ≠ a0 := by
    intro h
    apply hg1
    have h1 : algebraMap k K (g.eval c1) = 0 := by
      rw [← Polynomial.eval₂_at_apply (algebraMap k K) c1,
        ← Polynomial.eval_map (algebraMap k K) (algebraMap k K c1), h, ha0root]
    exact (algebraMap k K).injective (by simpa using h1)
  have hc1b0 : algebraMap k K c1 ≠ b0 := by
    intro h
    apply hg1
    have h1 : algebraMap k K (g.eval c1) = 0 := by
      rw [← Polynomial.eval₂_at_apply (algebraMap k K) c1,
        ← Polynomial.eval_map (algebraMap k K) (algebraMap k K c1), h, hb0root]
    exact (algebraMap k K).injective (by simpa using h1)
  have hc2a0 : algebraMap k K c2 ≠ a0 := by
    intro h
    apply hg2
    have h1 : algebraMap k K (g.eval c2) = 0 := by
      rw [← Polynomial.eval₂_at_apply (algebraMap k K) c2,
        ← Polynomial.eval_map (algebraMap k K) (algebraMap k K c2), h, ha0root]
    exact (algebraMap k K).injective (by simpa using h1)
  have hc2b0 : algebraMap k K c2 ≠ b0 := by
    intro h
    apply hg2
    have h1 : algebraMap k K (g.eval c2) = 0 := by
      rw [← Polynomial.eval₂_at_apply (algebraMap k K) c2,
        ← Polynomial.eval_map (algebraMap k K) (algebraMap k K c2), h, hb0root]
    exact (algebraMap k K).injective (by simpa using h1)
  -- 互异
  have ha_inj : Function.Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd ((algebraMap k K).injective hij) hc12
    · exact absurd hij hc1a0
    · exact absurd hij hc1b0
    · exact absurd ((algebraMap k K).injective hij.symm) hc12
    · rfl
    · exact absurd hij hc2a0
    · exact absurd hij hc2b0
    · exact absurd hij.symm hc1a0
    · exact absurd hij.symm hc2a0
    · rfl
    · exact absurd hij hab
    · exact absurd hij.symm hc1b0
    · exact absurd hij.symm hc2b0
    · exact absurd hij.symm hab
    · rfl
  -- 分裂证书
  have hDmap : D.map (algebraMap k K)
      = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (a i)) := by
    rw [hD]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, hfac]
    rw [Fin.prod_univ_succ, Fin.prod_univ_three]
    have e0 : a 0 = algebraMap k K c1 := rfl
    have e1 : a (Fin.succ 0) = algebraMap k K c2 := rfl
    have e2 : a (Fin.succ 1) = a0 := rfl
    have e3 : a (Fin.succ 2) = b0 := rfl
    rw [e0, e1, e2, e3]
    ring
  exact norm_AQ_three_of_base_change_quartic (k := k) K (N := 2) hcardK
    hDmonic hdegD hφ1 hφ3 ha_inj hDmap

/-- **`(2,2)` 型四次的首项系数**：`D = g1·g2`（互异不可约二次）。 -/
theorem norm_AQ_three_quartic_quadratic_quadratic (p : ℕ) [Fact p.Prime] [CharP k p]
    {D g1 g2 : k[X]} (hD : D = g1 * g2)
    (hg1 : g1.Monic) (hg1irr : Irreducible g1) (hg1deg : g1.natDegree = 2)
    (hg2 : g2.Monic) (hg2irr : Irreducible g2) (hg2deg : g2.natDegree = 2)
    (hne : g1 ≠ g2)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) (hφ3 : φ.1 ^ 3 = 1) :
    ‖AQ (kummerRes φ.1 D) 3‖ = (Real.sqrt (Fintype.card k)) ^ 3 := by
  classical
  have hDmonic : D.Monic := by
    rw [hD]
    exact hg1.mul hg2
  have hdegD : D.natDegree = 4 := by
    rw [hD, Polynomial.natDegree_mul hg1.ne_zero hg2.ne_zero, hg1deg, hg2deg]
  -- 二次扩张
  let K := FiniteField.Extension k p 2
  haveI : NeZero (2 : ℕ) := ⟨by norm_num⟩
  have hcardK : Fintype.card K = Fintype.card k ^ 2 := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := k) p 2,
      ← Nat.card_eq_fintype_card]
  obtain ⟨a0, b0, hab, hfac1⟩ := exists_roots_quadratic (K := K) hcardK hg1 hg1irr hg1deg
  obtain ⟨c0, d0, hcd, hfac2⟩ := exists_roots_quadratic (K := K) hcardK hg2 hg2irr hg2deg
  let a : Fin 4 → K := ![a0, b0, c0, d0]
  have ha0root : (g1.map (algebraMap k K)).eval a0 = 0 := by
    rw [hfac1]; simp
  have hb0root : (g1.map (algebraMap k K)).eval b0 = 0 := by
    rw [hfac1]; simp
  have hc0root : (g2.map (algebraMap k K)).eval c0 = 0 := by
    rw [hfac2]; simp
  have hd0root : (g2.map (algebraMap k K)).eval d0 = 0 := by
    rw [hfac2]; simp
  -- 两族根不相交
  have hdisj : ∀ x : K, (g1.map (algebraMap k K)).eval x = 0 →
      (g2.map (algebraMap k K)).eval x = 0 → False := by
    intro x h1 h2
    have hm1 : g1 = minpoly k x := by
      refine minpoly.eq_of_irreducible_of_monic hg1irr ?_ hg1
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact h1
    have hm2 : g2 = minpoly k x := by
      refine minpoly.eq_of_irreducible_of_monic hg2irr ?_ hg2
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact h2
    exact hne (hm1.trans hm2.symm)
  have hac : a0 ≠ c0 := by
    intro h
    exact hdisj a0 ha0root (h ▸ hc0root)
  have had : a0 ≠ d0 := by
    intro h
    exact hdisj a0 ha0root (h ▸ hd0root)
  have hbc : b0 ≠ c0 := by
    intro h
    exact hdisj b0 hb0root (h ▸ hc0root)
  have hbd : b0 ≠ d0 := by
    intro h
    exact hdisj b0 hb0root (h ▸ hd0root)
  -- 互异
  have ha_inj : Function.Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab
    · exact absurd hij hac
    · exact absurd hij had
    · exact absurd hij.symm hab
    · rfl
    · exact absurd hij hbc
    · exact absurd hij hbd
    · exact absurd hij.symm hac
    · exact absurd hij.symm hbc
    · rfl
    · exact absurd hij hcd
    · exact absurd hij.symm had
    · exact absurd hij.symm hbd
    · exact absurd hij.symm hcd
    · rfl
  -- 分裂证书
  have hDmap : D.map (algebraMap k K)
      = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (a i)) := by
    rw [hD]
    simp only [Polynomial.map_mul, hfac1, hfac2]
    rw [Fin.prod_univ_succ, Fin.prod_univ_three]
    have e0 : a 0 = a0 := rfl
    have e1 : a (Fin.succ 0) = b0 := rfl
    have e2 : a (Fin.succ 1) = c0 := rfl
    have e3 : a (Fin.succ 2) = d0 := rfl
    rw [e0, e1, e2, e3]
    ring
  exact norm_AQ_three_of_base_change_quartic (k := k) K (N := 2) hcardK
    hDmonic hdegD hφ1 hφ3 ha_inj hDmap

end Kummer
end FormalDerivativeRiemann
