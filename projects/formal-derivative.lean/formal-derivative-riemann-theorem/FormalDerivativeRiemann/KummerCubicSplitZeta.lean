import FormalDerivativeRiemann.KummerQuadraticZeta
import FormalDerivativeRiemann.KummerCubicSplitLFactor

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `r = 3` 分裂三次的 zeta 闭式与临界线（逻辑块 S5c-2b）

S2 的 `AQ_kummer_split_eq_zero` 给出：`D = ∏_{a∈s}(X−a)`（`#s = 3`）时，
每个非平凡扭特征的 Euler 系数满足 `A_n = 0`（`n ≥ 3`）。于是 S5c-2a 的
二次 L 闭式可以直接代入，得到

`Z_D(u) = ∏_{φ≠1} L_A^φ(u) · (1−u)⁻¹ · (1−qu)⁻¹`，

其中 `L_A^φ(u) = 1 + A_1(φ)u + A_2(φ)u²`。S5c-1 已把每个因子分解为

`L_A^φ(u) = (1−u)(1 + (1+A_1(φ))u)`，且第二个根满足 `‖u‖² = q⁻¹`。

本文件把多项式分子 `∏_φ L_A^φ` 记作 `LKpolyQuad s`，据此定义有理形式
`zetaFunQuad`，并证明其非极点零点的 RH 与临界线版本：

* `ZKserG_split_cubic_eq_ratio` / `ZKserG_split_cubic_eq_poly`；
* `LKpolyQuad_eval_zero_normSq`：分子的根只有 `u=1` 与 `‖u‖²=q⁻¹`；
* `zetaFunQuad_zero_RH`、`zetaFunQuad_critical_line`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {m : ℕ}

/-! ## 分裂三次的 Euler 系数消失 -/

/-- 分裂三次（`#s = 3`）的非平凡扭特征在 `n ≥ 3` 处 `A_n = 0`。 -/
theorem AQ_split_cubic_eq_zero {s : Finset k} (hs : s.card = 3)
    (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1) {n : ℕ} (hn : 3 ≤ n) :
    AQ (kummerRes φ (∏ a ∈ s, (Polynomial.X - Polynomial.C a))) n = 0 := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have h := AQ_kummer_split_eq_zero hne φ hφ1
    (D := ∏ a ∈ s, (Polynomial.X - Polynomial.C a)) rfl (n := n) (by omega)
  exact h

/-! ## zeta 闭式（分裂三次，`m = 3`） -/

/-- **分裂三次的 zeta 闭式**：
`Z_D = ∏_{φ≠1}(1 + A_1 u + A_2 u²)·(1−u)⁻¹·(1−qu)⁻¹`。 -/
theorem ZKserG_split_cubic_eq_ratio {s : Finset k} (hs : s.card = 3) :
    ZKserG (k := k) (m := 3) (∏ a ∈ s, (Polynomial.X - Polynomial.C a))
      = ZratQuad (k := k) (m := 3) (∏ a ∈ s, (Polynomial.X - Polynomial.C a)) := by
  refine ZKserG_eq_ratio_quad _ ?_ (fun φ hφ n hn => ?_)
  · have hdeg : (∏ a ∈ s, (Polynomial.X - Polynomial.C a)).natDegree = s.card := by
      rw [natDegree_prod _ _ (fun a _ => (monic_X_sub_C a).ne_zero)]
      simp
    rw [hdeg]
    omega
  · rw [sK, Finset.mem_erase] at hφ
    obtain ⟨hne, -⟩ := hφ
    have hφ1 : φ.1 ≠ 1 := fun h1 => hne (Subtype.ext h1)
    exact AQ_split_cubic_eq_zero hs φ.1 hφ1 hn

/-! ## 多项式分子与有理形式 -/

/-- 分裂三次的二次 L 多项式（多项式形式）：`∏_{φ≠1} L_A^φ(u)`。 -/
noncomputable def LKpolyQuad (s : Finset k) : ℂ[X] :=
  ∏ φ ∈ sK (k := k) (m := 3), LaffSplit s φ.1

/-- 每个因子的幂级数与多项式一致（`A_0 = 1`）。 -/
theorem coe_LaffSplit_eq_LserQuad {s : Finset k} (φ : Xm k 3) :
    ((LaffSplit s φ.1 : ℂ[X]) : ℂ⟦X⟧)
      = LserQuad φ (∏ a ∈ s, (Polynomial.X - Polynomial.C a)) := by
  have h0 : AQ (kummerRes φ.1 (∏ a ∈ s, (Polynomial.X - Polynomial.C a))) 0 = 1 :=
    AQ_zero _ (kummerRes_one φ.1 _)
  simp [LaffSplit, LserQuad, h0]

/-- 多项式分子与幂级数分子一致。 -/
theorem coe_LKpolyQuad {s : Finset k} :
    ((LKpolyQuad s : ℂ[X]) : ℂ⟦X⟧)
      = LKserQuad (k := k) (m := 3) (∏ a ∈ s, (Polynomial.X - Polynomial.C a)) := by
  classical
  have h : ∀ t : Finset (Xm k 3),
      ((∏ φ ∈ t, LaffSplit s φ.1 : ℂ[X]) : ℂ⟦X⟧)
        = ∏ φ ∈ t, LserQuad φ (∏ a ∈ s, (Polynomial.X - Polynomial.C a)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih,
        ← coe_LaffSplit_eq_LserQuad]
      simp
  exact h (sK (k := k) (m := 3))

/-- **分裂三次的 zeta 闭式（多项式分子形式）**：
`Z_D = (∏_φ L_A^φ)·(1−u)⁻¹·(1−qu)⁻¹`。 -/
theorem ZKserG_split_cubic_eq_poly {s : Finset k} (hs : s.card = 3) :
    ZKserG (k := k) (m := 3) (∏ a ∈ s, (Polynomial.X - Polynomial.C a))
      = ((LKpolyQuad s : ℂ[X]) : ℂ⟦X⟧) * geomOne
        * geomGeom (Fintype.card k : ℂ) := by
  rw [ZKserG_split_cubic_eq_ratio hs, ZratQuad, ← coe_LKpolyQuad]

/-! ## 非极点零点与临界线 -/

/-- `LKpolyQuad` 的零点都在临界圆（或 `u = 1` 的 ∞ 伪根）。 -/
theorem LKpolyQuad_eval_zero_normSq {s : Finset k} (hs : s.card = 3)
    {u : ℂ} (h : (LKpolyQuad s).eval u = 0) (hu1 : u ≠ 1) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  classical
  rw [LKpolyQuad, Polynomial.eval_prod] at h
  rw [Finset.prod_eq_zero_iff] at h
  obtain ⟨φ, hφmem, hφ0⟩ := h
  rw [sK, Finset.mem_erase] at hφmem
  obtain ⟨hne, -⟩ := hφmem
  have hφ1 : φ.1 ≠ 1 := fun h1 => hne (Subtype.ext h1)
  have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
  rcases LaffSplit_root hs φ.1 hφ1 hφ3 hφ0 with h1 | h1
  · exact absurd h1 hu1
  · exact h1

/-- 分裂三次的 zeta 有理形式。 -/
noncomputable def zetaFunQuad (s : Finset k) (u : ℂ) : ℂ :=
  (LKpolyQuad s).eval u / ((1 - u) * (1 - (Fintype.card k : ℂ) * u))

theorem zetaFunQuad_eq_zero_iff {s : Finset k} {u : ℂ} (hu : u ≠ 1)
    (huq : (Fintype.card k : ℂ) * u ≠ 1) :
    zetaFunQuad s u = 0 ↔ (LKpolyQuad s).eval u = 0 := by
  unfold zetaFunQuad
  have hden : ((1 - u) * (1 - (Fintype.card k : ℂ) * u)) ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu)) (sub_ne_zero.mpr ?_)
    intro h
    exact huq (by linear_combination -h)
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hden
  · intro h
    exact Or.inl h

/-- **分裂三次的 ζ 形式 RH**：非极点零点满足 `‖u‖² = q⁻¹`。 -/
theorem zetaFunQuad_zero_RH {s : Finset k} (hs : s.card = 3)
    {u : ℂ} (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1)
    (hZ : zetaFunQuad s u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ :=
  LKpolyQuad_eval_zero_normSq hs ((zetaFunQuad_eq_zero_iff hu huq).mp hZ) hu

/-- **分裂三次的临界线**：`u = q^{-σ}` 为非极点零点 ⇒ `Re σ = 1/2`。 -/
theorem zetaFunQuad_critical_line {s : Finset k} (hs : s.card = 3)
    {u σ : ℂ} (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1)
    (hZ : zetaFunQuad s u = 0) (hsig : u = (Fintype.card k : ℂ) ^ (-σ)) :
    σ.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (zetaFunQuad_zero_RH hs hu huq hZ) hsig

end Kummer
end FormalDerivativeRiemann
