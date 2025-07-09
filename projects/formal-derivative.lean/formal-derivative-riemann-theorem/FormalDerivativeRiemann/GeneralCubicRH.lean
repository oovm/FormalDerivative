import FormalDerivativeRiemann.GeneralCubicIrredClosed
import FormalDerivativeRiemann.GeneralCubicMixedClosed
import FormalDerivativeRiemann.GeneralCubicL
import FormalDerivativeRiemann.BombieriTower
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 一般三次曲线的无条件临界线

`BombieriTower` 把整塔一致界转成二次 L 多项式零点的尖锐模长，但当时把
逆根 `α, β` 作为假设。本文件构造这对逆根并组装三类三次模的无条件结论：

* `exists_reciprocal_roots`：任意 `a, q : ℂ` 存在 `αβ = q`、`α+β = -a`
  （`X² + aX + q` 的根，`IsAlgClosed.exists_pow_nat_eq` 的求根公式版）；
* `Lmixed_root_normSq_of_A2`、`Lmixed_critical_line_of_A2`：
  在 `A_2 = q` 下直接给出 `L(u)=1+A_1u+qu²` 零点的 `‖u‖²=q⁻¹` 与 `Re s=1/2`；
* `LQirred_root_normSq_of_bombieri`、`LQirred_critical_line_of_bombieri`：
  不可约三次的 L 级数 `Σ A_n u^n` 的无条件临界线（尺寸输入由 Bombieri
  偶数层塔提供，不再需要判别式假设 `A_1²≤4q`）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

section A2

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p m : ℕ} [Fact p.Prime] [CharP k p]

/-- **`A_2 = q` ⇒ 尖锐根模长**（逆根由 `exists_reciprocal_roots` 构造）。 -/
theorem Lmixed_root_normSq_of_A2 {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq3 : 3 ≤ Fintype.card k)
    (hf : f.Monic) (hdeg : f.natDegree = 3)
    (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ)) (hk : ringChar k ≠ 2)
    {u : ℂ} (hu : LmixedPoly f u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  exact Lmixed_root_normSq_of_bombieri_odd (p := p) (m := m) hp2 hcardk hq3 hf hdeg h2 hk hu

/-- **`A_2 = q` ⇒ 临界线**（`u = q^{-s}` 时 `Re s = 1/2`）。 -/
theorem Lmixed_critical_line_of_A2 {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq3 : 3 ≤ Fintype.card k)
    (hf : f.Monic) (hdeg : f.natDegree = 3)
    (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ)) (hk : ringChar k ≠ 2)
    {u s : ℂ} (hu : LmixedPoly f u = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  exact Lmixed_critical_line_of_bombieri_odd (p := p) (m := m) hp2 hcardk hq3 hf hdeg h2 hk
    hu hs

end A2

/-! ## 不可约三次 -/

section Irred

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p m : ℕ} [Fact p.Prime] [CharP k p]

/-- **不可约三次曲线的尖锐根模长**（无条件）：`L` 级数的每个复零点满足
`‖u‖² = q⁻¹`。 -/
theorem LQirred_root_normSq_of_bombieri {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq3 : 3 ≤ Fintype.card k)
    (hf : f.Monic) (hdeg : f.natDegree = 3) (hirr : Irreducible f)
    (hk : ringChar k ≠ 2) {u : ℂ}
    (hu : (∑' n : ℕ, AQ (chiResC f) n * u ^ n) = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have h2 := AQ_irred_two p hf hdeg hirr hk
  rw [LQirred_eq_poly p hf hdeg hirr hk u] at hu
  exact Lmixed_root_normSq_of_A2 (p := p) (m := m) hp2 hcardk hq3 hf hdeg h2 hk hu

/-- **不可约三次曲线的临界线**（无条件）。 -/
theorem LQirred_critical_line_of_bombieri {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq3 : 3 ≤ Fintype.card k)
    (hf : f.Monic) (hdeg : f.natDegree = 3) (hirr : Irreducible f)
    (hk : ringChar k ≠ 2) {u s : ℂ}
    (hu : (∑' n : ℕ, AQ (chiResC f) n * u ^ n) = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have h2 := AQ_irred_two p hf hdeg hirr hk
  rw [LQirred_eq_poly p hf hdeg hirr hk u] at hu
  exact Lmixed_critical_line_of_A2 (p := p) (m := m) hp2 hcardk hq3 hf hdeg h2 hk hu hs

end Irred

/-! ## 混合三次：`f = (X−c)·g`，`g` 首一不可约二次 -/

section Mixed

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p m : ℕ} [Fact p.Prime] [CharP k p]

/-- **混合三次曲线的尖锐根模长**（无条件）。 -/
theorem LQmixed_root_normSq_of_bombieri (c : k) (g : k[X]) [Fact (Irreducible g)]
    [Fintype (AdjoinRoot g)] [DecidableEq (AdjoinRoot g)]
    (hp2 : p ≠ 2) (hcardk : Fintype.card k = p ^ m) (hq3 : 3 ≤ Fintype.card k)
    (hg : g.Monic) (hirr : Irreducible g) (hdeg : g.natDegree = 2)
    {α β : k} (hgαβ : g = X ^ 2 + C α * X + C β)
    (hk : ringChar k ≠ 2) {u : ℂ}
    (hu : (∑' n : ℕ, AQ (chiResC ((X - C c) * g)) n * u ^ n) = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have h2 := AQ_mixed_two c g hg hirr hdeg hgαβ hk
  have hfm : ((X - C c) * g).Monic := (monic_X_sub_C c).mul hg
  have hdeg3 : ((X - C c) * g).natDegree = 3 := by
    rw [natDegree_mul (X_sub_C_ne_zero c) hg.ne_zero, natDegree_X_sub_C, hdeg]
  rw [LQmixed_eq_poly hfm hdeg3 h2 hk u] at hu
  exact Lmixed_root_normSq_of_A2 (p := p) (m := m) hp2 hcardk hq3 hfm hdeg3 h2 hk hu

/-- **混合三次曲线的临界线**（无条件）。 -/
theorem LQmixed_critical_line_of_bombieri (c : k) (g : k[X]) [Fact (Irreducible g)]
    [Fintype (AdjoinRoot g)] [DecidableEq (AdjoinRoot g)]
    (hp2 : p ≠ 2) (hcardk : Fintype.card k = p ^ m) (hq3 : 3 ≤ Fintype.card k)
    (hg : g.Monic) (hirr : Irreducible g) (hdeg : g.natDegree = 2)
    {α β : k} (hgαβ : g = X ^ 2 + C α * X + C β)
    (hk : ringChar k ≠ 2) {u s : ℂ}
    (hu : (∑' n : ℕ, AQ (chiResC ((X - C c) * g)) n * u ^ n) = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have h2 := AQ_mixed_two c g hg hirr hdeg hgαβ hk
  have hfm : ((X - C c) * g).Monic := (monic_X_sub_C c).mul hg
  have hdeg3 : ((X - C c) * g).natDegree = 3 := by
    rw [natDegree_mul (X_sub_C_ne_zero c) hg.ne_zero, natDegree_X_sub_C, hdeg]
  rw [LQmixed_eq_poly hfm hdeg3 h2 hk u] at hu
  exact Lmixed_critical_line_of_A2 (p := p) (m := m) hp2 hcardk hq3 hfm hdeg3 h2 hk hu hs

end Mixed

/-! ## 分裂三次：三个互异根 -/

section Split

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p m : ℕ} [Fact p.Prime] [CharP k p]

/-- **分裂三次曲线的尖锐根模长**（无条件）。 -/
theorem LQsplit_root_normSq_of_bombieri {a b c : k} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hp2 : p ≠ 2) (hcardk : Fintype.card k = p ^ m)
    (hq3 : 3 ≤ Fintype.card k) (hk : ringChar k ≠ 2) {u : ℂ}
    (hu : (∑' n : ℕ, AQ (chiResC (Mabc a b c)) n * u ^ n) = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hchi : chiResC (Mabc a b c) = chiQCabc a b c := by
    funext P
    exact chiResC_split a b c P
  have h2 : AQ (chiResC (Mabc a b c)) 2 = (Fintype.card k : ℂ) := by
    rw [hchi]
    exact AQabc_two hab hac hbc hk
  have hfm : (Mabc a b c).Monic := monic_Mabc a b c
  have hdeg3 : (Mabc a b c).natDegree = 3 := natDegree_Mabc a b c
  rw [LQmixed_eq_poly hfm hdeg3 h2 hk u] at hu
  exact Lmixed_root_normSq_of_A2 (p := p) (m := m) hp2 hcardk hq3 hfm hdeg3 h2 hk hu

/-- **分裂三次曲线的临界线**（无条件）。 -/
theorem LQsplit_critical_line_of_bombieri {a b c : k} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hp2 : p ≠ 2) (hcardk : Fintype.card k = p ^ m)
    (hq3 : 3 ≤ Fintype.card k) (hk : ringChar k ≠ 2) {u s : ℂ}
    (hu : (∑' n : ℕ, AQ (chiResC (Mabc a b c)) n * u ^ n) = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have hchi : chiResC (Mabc a b c) = chiQCabc a b c := by
    funext P
    exact chiResC_split a b c P
  have h2 : AQ (chiResC (Mabc a b c)) 2 = (Fintype.card k : ℂ) := by
    rw [hchi]
    exact AQabc_two hab hac hbc hk
  have hfm : (Mabc a b c).Monic := monic_Mabc a b c
  have hdeg3 : (Mabc a b c).natDegree = 3 := natDegree_Mabc a b c
  rw [LQmixed_eq_poly hfm hdeg3 h2 hk u] at hu
  exact Lmixed_critical_line_of_A2 (p := p) (m := m) hp2 hcardk hq3 hfm hdeg3 h2 hk hu hs

end Split

/-! ## 任意平方自由首一三次：一般三次曲线 RH -/

section AllCubic

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p m : ℕ} [Fact p.Prime] [CharP k p]

/-- **任意光滑（平方自由）首一三次曲线的尖锐根模长**：
对 `L` 级数的每个复零点有 `‖u‖² = q⁻¹`。按 `f` 的三类因子形状分派：
无根（不可约）、`(X−c)·不可约二次`（混合）、三个互异根（分裂）。 -/
theorem LQcubic_root_normSq {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq3 : 3 ≤ Fintype.card k)
    (hf : f.Monic) (hdeg : f.natDegree = 3) (hsf : Squarefree f)
    (hk : ringChar k ≠ 2) {u : ℂ}
    (hu : (∑' n : ℕ, AQ (chiResC f) n * u ^ n) = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  classical
  have hXnotunit : ∀ r : k, ¬ IsUnit (X - C r : k[X]) := by
    intro r hunit
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_X_sub_C] at hunit
    exact one_ne_zero hunit
  by_cases hroot : ∃ r : k, f.IsRoot r
  · obtain ⟨r, hr⟩ := hroot
    obtain ⟨g, hfac⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hgmonic : g.Monic := (monic_X_sub_C r).of_mul_monic_left (hfac ▸ hf)
    have hgdeg : g.natDegree = 2 := by
      have h1 : f.natDegree = (X - C r : k[X]).natDegree + g.natDegree := by
        rw [hfac, Monic.natDegree_mul (monic_X_sub_C r) hgmonic]
      rw [hdeg, natDegree_X_sub_C] at h1
      omega
    have hgr : ¬ g.IsRoot r := by
      intro hgr
      obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hgr
      refine hXnotunit r (hsf _ ?_)
      exact ⟨h, by rw [hfac, hh]; ring⟩
    by_cases hgroot : ∃ s : k, g.IsRoot s
    · -- 分裂情形：三个互异根
      obtain ⟨s, hs⟩ := hgroot
      obtain ⟨h, hgh⟩ := Polynomial.dvd_iff_isRoot.mpr hs
      have hhmonic : h.Monic := (monic_X_sub_C s).of_mul_monic_left (hgh ▸ hgmonic)
      have hhdeg : h.natDegree = 1 := by
        have h1 : g.natDegree = (X - C s : k[X]).natDegree + h.natDegree := by
          rw [hgh, Monic.natDegree_mul (monic_X_sub_C s) hhmonic]
        rw [hgdeg, natDegree_X_sub_C] at h1
        omega
      set t : k := -(h.coeff 0) with ht
      have hheq : h = X - C t := by
        conv_lhs => rw [hhmonic.eq_X_add_C hhdeg]
        rw [ht, Polynomial.C_neg, sub_neg_eq_add]
      have hfM : f = Mabc r s t := by
        rw [hfac, hgh, hheq, Mabc]
        ring
      have hrs : r ≠ s := by
        intro hrs
        exact hgr (hrs.symm ▸ hs)
      have hrt : r ≠ t := by
        intro hrt
        refine hXnotunit r (hsf _ ?_)
        refine ⟨X - C s, ?_⟩
        rw [hfM, Mabc, ← hrt]
        ring
      have hst : s ≠ t := by
        intro hst
        refine hXnotunit s (hsf _ ?_)
        refine ⟨X - C r, ?_⟩
        rw [hfac, hgh, hheq, ← hst]
        ring
      have hchi : chiResC f = chiResC (Mabc r s t) := by rw [hfM]
      rw [hchi] at hu
      exact LQsplit_root_normSq_of_bombieri hrs hrt hst hp2 hcardk hq3 hk hu
    · -- 混合情形：`(X−r)·g`，`g` 无根故不可约
      have hgirr : Irreducible g := by
        refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
        · rw [hgdeg]
          norm_num
        · intro x hx
          exact hgroot ⟨x, hx⟩
      have hgαβ : g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
        conv_lhs => rw [hgmonic.as_sum]
        rw [hgdeg]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, pow_zero]
        ring_nf
      haveI : Fact (Irreducible g) := ⟨hgirr⟩
      haveI : Fintype (AdjoinRoot g) := by
        classical
        exact Fintype.ofEquiv _ (AdjoinRoot.powerBasis' hgmonic).basis.equivFun.symm.toEquiv
      haveI : DecidableEq (AdjoinRoot g) := Classical.decEq _
      have hchi : chiResC f = chiResC ((X - C r) * g) := by rw [hfac]
      rw [hchi] at hu
      exact LQmixed_root_normSq_of_bombieri r g hp2 hcardk hq3 hgmonic hgirr hgdeg hgαβ hk hu
  · -- 不可约情形
    have hfirr : Irreducible f := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
      · rw [hdeg]
        norm_num
      · intro x hx
        exact hroot ⟨x, hx⟩
    exact LQirred_root_normSq_of_bombieri hp2 hcardk hq3 hf hdeg hfirr hk hu

/-- **任意光滑首一三次曲线的临界线**：`u = q^{-s}` 为零点时 `Re s = 1/2`。 -/
theorem LQcubic_critical_line {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq3 : 3 ≤ Fintype.card k)
    (hf : f.Monic) (hdeg : f.natDegree = 3) (hsf : Squarefree f)
    (hk : ringChar k ≠ 2) {u s : ℂ}
    (hu : (∑' n : ℕ, AQ (chiResC f) n * u ^ n) = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have hq1 : (1 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hroot := LQcubic_root_normSq hp2 hcardk hq3 hf hdeg hsf hk hu
  have hqcast : (((Fintype.card k : ℝ)) : ℂ) = (Fintype.card k : ℂ) := by
    push_cast
    ring
  have hs' : u = (((Fintype.card k : ℝ)) : ℂ) ^ (-s) := by
    rw [hs, hqcast]
  exact critical_line_of_root_normSq hq1 hroot hs'

/-- **一般三次函数域的 Riemann 猜想**（奇特征、`#k ≥ 3`、平方自由首一三次）：
零点的尖锐模长与临界线同时成立。 -/
theorem cubic_functionField_RH {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq3 : 3 ≤ Fintype.card k)
    (hf : f.Monic) (hdeg : f.natDegree = 3) (hsf : Squarefree f)
    (hk : ringChar k ≠ 2) :
    (∀ u : ℂ, (∑' n : ℕ, AQ (chiResC f) n * u ^ n) = 0 →
        ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹) ∧
    (∀ s : ℂ, (∑' n : ℕ, AQ (chiResC f) n * ((Fintype.card k : ℂ) ^ (-s)) ^ n) = 0 →
        s.re = 1 / 2) :=
  ⟨fun _ hu => LQcubic_root_normSq hp2 hcardk hq3 hf hdeg hsf hk hu,
    fun _ h => LQcubic_critical_line hp2 hcardk hq3 hf hdeg hsf hk h rfl⟩

end AllCubic

end FormalDerivativeRiemann
