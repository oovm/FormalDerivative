import FormalDerivativeRiemann.KummerQuarticRHTypes

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# 平方自由首一四次的因式分类与统一首项系数（逻辑块 S14）

对任意平方自由首一四次 `D`，按 `D` 在基域上的因式分解类型分类：

* `(4)`：不可约（S7d）；
* `(1,3)`：线性 × 不可约三次（S11）；
* `(1,1,2)`：两个线性 × 不可约二次（S12）；
* `(2,2)`：两个互异不可约二次（S12）；
* `(1,1,1,1)`：四个互异线性因子（S6c）。

由此得到与类型无关的**统一首项系数定理** `norm_AQ_three_quartic_squarefree`
（`‖A_3‖ = q^{3/2}`），以及单一的无条件四次 RH。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-! ## 平方自由的基本引理 -/

/-- 平方自由多项式中，任何线性因子的平方都不能整除它。 -/
theorem not_sq_dvd_of_squarefree {D : k[X]} (hsf : Squarefree D) (c : k) :
    ¬ (Polynomial.X - Polynomial.C c) ^ 2 ∣ D := by
  intro h
  have h2 : (Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C c) ∣ D := by
    simpa [pow_two] using h
  have hu : IsUnit (Polynomial.X - Polynomial.C c) := hsf _ h2
  have hdeg : (Polynomial.X - Polynomial.C c : k[X]).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit hu
  rw [Polynomial.natDegree_X_sub_C] at hdeg
  exact Nat.one_ne_zero hdeg

/-- 若 `(X − c) · h ∣ D` 且 `D` 平方自由，则 `h(c) ≠ 0`。 -/
theorem not_isRoot_of_squarefree_of_mul_dvd {D h : k[X]} {c : k} (hsf : Squarefree D)
    (hdvd : (Polynomial.X - Polynomial.C c) * h ∣ D) : ¬ h.IsRoot c := by
  intro hroot
  obtain ⟨r, hr⟩ := (Polynomial.dvd_iff_isRoot).mpr hroot
  obtain ⟨s, hs⟩ := hdvd
  have hsq : (Polynomial.X - Polynomial.C c) ^ 2 ∣ D := by
    refine ⟨r * s, ?_⟩
    rw [pow_two, hs, hr]
    ring
  exact not_sq_dvd_of_squarefree hsf c hsq

/-- 无根多项式不能有首一线性因子。 -/
theorem false_of_no_root_of_linear_dvd {D f : k[X]} (hroot : ∀ c : k, ¬ D.IsRoot c)
    (hf : f.Monic) (hfdeg : f.natDegree = 1) (hdvd : f ∣ D) : False := by
  obtain ⟨g, hg⟩ := hdvd
  have hf_eq : f = Polynomial.X + Polynomial.C (f.coeff 0) := hf.eq_X_add_C hfdeg
  apply hroot (-f.coeff 0)
  refine Polynomial.IsRoot.def.mpr ?_
  rw [hg, Polynomial.eval_mul, hf_eq]
  simp

/-- 若 `D = ∏ (X − a i)` 平方自由，则 `a` 单射。 -/
theorem injective_of_squarefree_prod {n : ℕ} {a : Fin n → k} {D : k[X]}
    (hsf : Squarefree D) (hD : D = ∏ i : Fin n, (Polynomial.X - Polynomial.C (a i))) :
    Function.Injective a := by
  classical
  have hkey : ∀ {i j : Fin n}, i ≠ j → a i = a j →
      (Polynomial.X - Polynomial.C (a i)) * (Polynomial.X - Polynomial.C (a i)) ∣ D := by
    intro i j hij heq
    rw [hD]
    refine ⟨∏ l ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j,
      (Polynomial.X - Polynomial.C (a l)), ?_⟩
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
      (fun l => Polynomial.X - Polynomial.C (a l)) (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase ((Finset.univ : Finset (Fin n)).erase i)
      (fun l => Polynomial.X - Polynomial.C (a l))
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    rw [← heq]
    ring
  intro i j hij
  by_contra hne
  exact not_sq_dvd_of_squarefree hsf (a i)
    (by simpa [pow_two] using hkey hne hij)

/-! ## 统一首项系数 -/

/-- **平方自由首一四次的首项系数**（类型无关的统一形式）：
`‖A_3‖ = q^{3/2}`。 -/
theorem norm_AQ_three_quartic_squarefree {D : k[X]} (hD : D.Monic) (hdeg : D.natDegree = 4)
    (hsf : Squarefree D) (p : ℕ) [Fact p.Prime] [CharP k p]
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) (hφ3 : φ.1 ^ 3 = 1) :
    ‖AQ (kummerRes φ.1 D) 3‖ = (Real.sqrt (Fintype.card k)) ^ 3 := by
  classical
  by_cases hroot : ∃ c : k, D.IsRoot c
  · -- (a) `D` 有线性因子
    obtain ⟨c, hcroot⟩ := hroot
    obtain ⟨g, hDg⟩ := (Polynomial.dvd_iff_isRoot).mpr hcroot
    have hXc : (Polynomial.X - Polynomial.C c : k[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero c
    have hgmonic : g.Monic :=
      (Polynomial.monic_X_sub_C c).of_mul_monic_left (by rw [← hDg]; exact hD)
    have hg0 : g ≠ 0 := hgmonic.ne_zero
    have hdegD : D.natDegree = 1 + g.natDegree := by
      rw [hDg, Polynomial.natDegree_mul hXc hg0, Polynomial.natDegree_X_sub_C]
    have hgdeg : g.natDegree = 3 := by omega
    have hgsf : Squarefree g :=
      hsf.squarefree_of_dvd ⟨Polynomial.X - Polynomial.C c, by rw [hDg, mul_comm]⟩
    have hgc : g.eval c ≠ 0 := by
      have hnot := not_isRoot_of_squarefree_of_mul_dvd hsf
        (h := g) ⟨1, by rw [hDg, mul_one]⟩
      intro h0
      exact hnot (Polynomial.IsRoot.def.mpr h0)
    by_cases hgirr : Irreducible g
    · -- (1,3)
      exact norm_AQ_three_quartic_linear_cubic p hDg hgmonic hgirr hgdeg hgc hφ1 hφ3
    · -- 三次 `g` 可约：提取第二线性因子
      have hg2le : 2 ≤ g.natDegree := by omega
      have hg3le : g.natDegree ≤ 3 := by omega
      have hgroots : g.roots ≠ 0 := by
        intro h
        exact hgirr ((hgmonic.irreducible_iff_roots_eq_zero_of_degree_le_three hg2le
          hg3le).mpr h)
      obtain ⟨c2, hc2mem⟩ := Multiset.exists_mem_of_ne_zero hgroots
      have hc2root : g.IsRoot c2 := (Polynomial.mem_roots hgmonic.ne_zero).mp hc2mem
      obtain ⟨q, hgeq⟩ := (Polynomial.dvd_iff_isRoot).mpr hc2root
      have hqmonic : q.Monic :=
        (Polynomial.monic_X_sub_C c2).of_mul_monic_left (by rw [← hgeq]; exact hgmonic)
      have hqdeg : q.natDegree = 2 := by
        have h := hgdeg
        rw [hgeq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c2) hqmonic.ne_zero,
          Polynomial.natDegree_X_sub_C] at h
        omega
      have hqsf : Squarefree q :=
        hgsf.squarefree_of_dvd ⟨Polynomial.X - Polynomial.C c2, by rw [hgeq, mul_comm]⟩
      have hc_ne_c2 : c ≠ c2 := by
        intro h
        have hgc2 : g.eval c2 = 0 := by rw [hgeq]; simp
        exact hgc (by rw [h]; exact hgc2)
      have hq_c : q.eval c ≠ 0 := by
        have hnot := not_isRoot_of_squarefree_of_mul_dvd hsf
          (h := (Polynomial.X - Polynomial.C c2) * q) ⟨1, by rw [hDg, hgeq, mul_one]⟩
        intro h0
        refine hnot (Polynomial.IsRoot.def.mpr ?_)
        show ((Polynomial.X - Polynomial.C c2) * q).eval c = 0
        rw [Polynomial.eval_mul, h0, mul_zero]
      have hq_c2 : q.eval c2 ≠ 0 := by
        have hnot := not_isRoot_of_squarefree_of_mul_dvd (c := c2) hsf
          (h := (Polynomial.X - Polynomial.C c) * q) ⟨1, by rw [hDg, hgeq]; ring⟩
        intro h0
        refine hnot (Polynomial.IsRoot.def.mpr ?_)
        show ((Polynomial.X - Polynomial.C c) * q).eval c2 = 0
        rw [Polynomial.eval_mul, h0, mul_zero]
      by_cases hqirr : Irreducible q
      · -- (1,1,2)
        have hD112 : D
            = (Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C c2) * q := by
          rw [hDg, hgeq]
          ring
        exact norm_AQ_three_quartic_linear_linear_quadratic p hD112 hqmonic hqirr hqdeg
          hc_ne_c2 hq_c hq_c2 hφ1 hφ3
      · -- (1,1,1,1)：二次 `q` 再分裂
        have hq2le : 2 ≤ q.natDegree := by omega
        have hq3le : q.natDegree ≤ 3 := by omega
        have hqroots : q.roots ≠ 0 := by
          intro h
          exact hqirr ((hqmonic.irreducible_iff_roots_eq_zero_of_degree_le_three hq2le
            hq3le).mpr h)
        obtain ⟨c3, hc3mem⟩ := Multiset.exists_mem_of_ne_zero hqroots
        have hc3root : q.IsRoot c3 := (Polynomial.mem_roots hqmonic.ne_zero).mp hc3mem
        obtain ⟨r, hqeq⟩ := (Polynomial.dvd_iff_isRoot).mpr hc3root
        have hrmonic : r.Monic :=
          (Polynomial.monic_X_sub_C c3).of_mul_monic_left (by rw [← hqeq]; exact hqmonic)
        have hrdeg : r.natDegree = 1 := by
          have h := hqdeg
          rw [hqeq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c3) hrmonic.ne_zero,
            Polynomial.natDegree_X_sub_C] at h
          omega
        have hr_eq : r = Polynomial.X + Polynomial.C (r.coeff 0) := hrmonic.eq_X_add_C hrdeg
        let c4 : k := -r.coeff 0
        have hr_eq2 : r = Polynomial.X - Polynomial.C c4 := by
          rw [hr_eq]
          simp [c4]
        let a : Fin 4 → k := ![c, c2, c3, c4]
        have hDsplit : D = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (a i)) := by
          rw [hDg, hgeq, hqeq, hr_eq2]
          rw [Fin.prod_univ_succ, Fin.prod_univ_three]
          have e0 : a 0 = c := rfl
          have e1 : a (Fin.succ 0) = c2 := rfl
          have e2 : a (Fin.succ 1) = c3 := rfl
          have e3 : a (Fin.succ 2) = c4 := rfl
          rw [e0, e1, e2, e3]
          ring
        have ha_inj : Function.Injective a := injective_of_squarefree_prod hsf hDsplit
        rw [hDsplit]
        exact norm_AQ_three_split_quartic (φ := φ.1) hφ1 hφ3 ha_inj
  · -- (b) `D` 无线性因子
    push Not at hroot
    by_cases hirr : Irreducible D
    · -- (4)
      let K := FiniteField.Extension k p 4
      letI : NeZero (4 : ℕ) := ⟨by norm_num⟩
      have hcardK : Fintype.card K = Fintype.card k ^ 4 := by
        rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := k) p 4,
          ← Nat.card_eq_fintype_card]
      exact norm_AQ_three_quartic_irreducible (K := K) hcardK hD hirr hdeg hφ1 hφ3
    · -- (2,2)
      have hDne1 : D ≠ 1 := by
        intro h
        rw [h] at hdeg
        simp at hdeg
      have hfac : ∃ f g : k[X], f.Monic ∧ g.Monic ∧ f * g = D ∧
          f.natDegree ≠ 0 ∧ g.natDegree ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hirr ((hD.irreducible_iff_natDegree).mpr ⟨hDne1, fun f g hf hg hfg => by
          by_cases hf0 : f.natDegree = 0
          · exact Or.inl hf0
          · exact Or.inr (hcon f g hf hg hfg hf0)⟩)
      obtain ⟨f, g, hf, hg, hfg, hf0, hg0⟩ := hfac
      have hdegsum : f.natDegree + g.natDegree = 4 := by
        have h := hdeg
        rw [← hfg, Polynomial.natDegree_mul hf.ne_zero hg.ne_zero] at h
        exact h
      have hnf1 : f.natDegree ≠ 1 := by
        intro h1
        exact false_of_no_root_of_linear_dvd hroot hf h1 ⟨g, hfg.symm⟩
      have hng1 : g.natDegree ≠ 1 := by
        intro h1
        exact false_of_no_root_of_linear_dvd hroot hg h1 ⟨f, by rw [← hfg, mul_comm]⟩
      have hf2 : f.natDegree = 2 := by omega
      have hg2 : g.natDegree = 2 := by omega
      have hfirr : Irreducible f := by
        refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
        · rw [hf2]
          exact Finset.mem_Icc.mpr (by norm_num)
        · intro x hx
          refine hroot x (Polynomial.IsRoot.def.mpr ?_)
          rw [← hfg, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hx, zero_mul]
      have hgirr : Irreducible g := by
        refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
        · rw [hg2]
          exact Finset.mem_Icc.mpr (by norm_num)
        · intro x hx
          refine hroot x (Polynomial.IsRoot.def.mpr ?_)
          rw [← hfg, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hx, mul_zero]
      have hne : f ≠ g := by
        intro heq
        have hsq : f * f ∣ D := ⟨1, by rw [← hfg, heq, mul_one]⟩
        have hu := hsf f hsq
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [hf2] at h0
        omega
      exact norm_AQ_three_quartic_quadratic_quadratic p hfg.symm hf hfirr hf2 hg hgirr hg2
        hne hφ1 hφ3

/-! ## 单一无条件四次 RH -/

/-- **平方自由首一四次的 Kummer L 无条件 RH**：`L_φ` 的每个零点满足
`‖u‖² = q⁻¹`。 -/
theorem LpolyGenR_root_normSq_quartic_squarefree_RH {D : k[X]} (hD : D.Monic)
    (hdeg : D.natDegree = 4) (hsf : Squarefree D)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp1 : p % 3 = 1)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) {u : ℂ} (hu : (LpolyGenR φ D 4).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
  exact LpolyGenR_root_normSq_quartic_general hD hdeg p hp1 hφ1
    (norm_AQ_three_quartic_squarefree hD hdeg hsf p hφ1 hφ3) hu

end Kummer
end FormalDerivativeRiemann
