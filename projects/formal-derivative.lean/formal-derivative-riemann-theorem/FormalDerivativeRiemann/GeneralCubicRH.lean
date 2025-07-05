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

/-- **逆根存在性**：任意 `a, q : ℂ` 存在 `α, β` 使 `αβ = q`、`α+β = -a`。 -/
theorem exists_reciprocal_roots (a q : ℂ) : ∃ α β : ℂ, α * β = q ∧ α + β = -a := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 4 * q) (by norm_num : 0 < 2)
  refine ⟨(-a + w) / 2, (-a - w) / 2, ?_, ?_⟩
  · have hw2 : w ^ 2 = a ^ 2 - 4 * q := hw
    field_simp
    linear_combination -hw2
  · ring

section A2

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p m : ℕ} [Fact p.Prime] [CharP k p]

/-- **`A_2 = q` ⇒ 尖锐根模长**（逆根由 `exists_reciprocal_roots` 构造）。 -/
theorem Lmixed_root_normSq_of_A2 {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq5 : 5 ≤ Fintype.card k)
    (hf : f.Monic) (hdeg : f.natDegree = 3)
    (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ)) (hk : ringChar k ≠ 2)
    {u : ℂ} (hu : LmixedPoly f u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  obtain ⟨α, β, hαβ, hsum⟩ :=
    exists_reciprocal_roots (AQ (chiResC f) 1) (Fintype.card k : ℂ)
  exact Lmixed_root_normSq_of_bombieri (p := p) (m := m) hp2 hcardk hq5 hf hdeg h2 hk
    hαβ hsum hu

/-- **`A_2 = q` ⇒ 临界线**（`u = q^{-s}` 时 `Re s = 1/2`）。 -/
theorem Lmixed_critical_line_of_A2 {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq5 : 5 ≤ Fintype.card k)
    (hf : f.Monic) (hdeg : f.natDegree = 3)
    (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ)) (hk : ringChar k ≠ 2)
    {u s : ℂ} (hu : LmixedPoly f u = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  obtain ⟨α, β, hαβ, hsum⟩ :=
    exists_reciprocal_roots (AQ (chiResC f) 1) (Fintype.card k : ℂ)
  exact Lmixed_critical_line_of_bombieri (p := p) (m := m) hp2 hcardk hq5 hf hdeg h2 hk
    hαβ hsum hu hs

end A2

/-! ## 不可约三次 -/

section Irred

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p m : ℕ} [Fact p.Prime] [CharP k p]

/-- **不可约三次曲线的尖锐根模长**（无条件）：`L` 级数的每个复零点满足
`‖u‖² = q⁻¹`。 -/
theorem LQirred_root_normSq_of_bombieri {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq5 : 5 ≤ Fintype.card k)
    (hf : f.Monic) (hdeg : f.natDegree = 3) (hirr : Irreducible f)
    (hk : ringChar k ≠ 2) {u : ℂ}
    (hu : (∑' n : ℕ, AQ (chiResC f) n * u ^ n) = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have h2 := AQ_irred_two p hf hdeg hirr hk
  rw [LQirred_eq_poly p hf hdeg hirr hk u] at hu
  exact Lmixed_root_normSq_of_A2 (p := p) (m := m) hp2 hcardk hq5 hf hdeg h2 hk hu

/-- **不可约三次曲线的临界线**（无条件）。 -/
theorem LQirred_critical_line_of_bombieri {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq5 : 5 ≤ Fintype.card k)
    (hf : f.Monic) (hdeg : f.natDegree = 3) (hirr : Irreducible f)
    (hk : ringChar k ≠ 2) {u s : ℂ}
    (hu : (∑' n : ℕ, AQ (chiResC f) n * u ^ n) = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have h2 := AQ_irred_two p hf hdeg hirr hk
  rw [LQirred_eq_poly p hf hdeg hirr hk u] at hu
  exact Lmixed_critical_line_of_A2 (p := p) (m := m) hp2 hcardk hq5 hf hdeg h2 hk hu hs

end Irred

/-! ## 混合三次：`f = (X−c)·g`，`g` 首一不可约二次 -/

section Mixed

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p m : ℕ} [Fact p.Prime] [CharP k p]

/-- **混合三次曲线的尖锐根模长**（无条件）。 -/
theorem LQmixed_root_normSq_of_bombieri (c : k) (g : k[X]) [Fact (Irreducible g)]
    [Fintype (AdjoinRoot g)] [DecidableEq (AdjoinRoot g)]
    (hp2 : p ≠ 2) (hcardk : Fintype.card k = p ^ m) (hq5 : 5 ≤ Fintype.card k)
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
  exact Lmixed_root_normSq_of_A2 (p := p) (m := m) hp2 hcardk hq5 hfm hdeg3 h2 hk hu

/-- **混合三次曲线的临界线**（无条件）。 -/
theorem LQmixed_critical_line_of_bombieri (c : k) (g : k[X]) [Fact (Irreducible g)]
    [Fintype (AdjoinRoot g)] [DecidableEq (AdjoinRoot g)]
    (hp2 : p ≠ 2) (hcardk : Fintype.card k = p ^ m) (hq5 : 5 ≤ Fintype.card k)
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
  exact Lmixed_critical_line_of_A2 (p := p) (m := m) hp2 hcardk hq5 hfm hdeg3 h2 hk hu hs

end Mixed

/-! ## 分裂三次：三个互异根 -/

section Split

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p m : ℕ} [Fact p.Prime] [CharP k p]

/-- **分裂三次曲线的尖锐根模长**（无条件）。 -/
theorem LQsplit_root_normSq_of_bombieri {a b c : k} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hp2 : p ≠ 2) (hcardk : Fintype.card k = p ^ m)
    (hq5 : 5 ≤ Fintype.card k) (hk : ringChar k ≠ 2) {u : ℂ}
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
  exact Lmixed_root_normSq_of_A2 (p := p) (m := m) hp2 hcardk hq5 hfm hdeg3 h2 hk hu

/-- **分裂三次曲线的临界线**（无条件）。 -/
theorem LQsplit_critical_line_of_bombieri {a b c : k} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hp2 : p ≠ 2) (hcardk : Fintype.card k = p ^ m)
    (hq5 : 5 ≤ Fintype.card k) (hk : ringChar k ≠ 2) {u s : ℂ}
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
  exact Lmixed_critical_line_of_A2 (p := p) (m := m) hp2 hcardk hq5 hfm hdeg3 h2 hk hu hs

end Split

end FormalDerivativeRiemann
