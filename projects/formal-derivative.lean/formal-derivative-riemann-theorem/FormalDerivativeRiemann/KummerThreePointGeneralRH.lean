import FormalDerivativeRiemann.KummerThreePointGeneral
import FormalDerivativeRiemann.KummerThreePointZeta

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 参数化三点覆盖：分子零点与 ζ 形式 RH（逻辑块 K5a）

把 K2a 的 `D = X(X−1)` 替换为满足

* `∀ φ≠1, ‖A_1(φ; D)‖ = √q`

的一般多项式 `D`（唯一需要的输入）。于是分子
`LK_G(u) = ∏_{φ≠1}(1 + A_1(φ;D)u)` 的零点都在 `‖u‖² = q⁻¹`，
有理 ζ 形式 `Z = LK_G/((1−u)(1−qu))` 的非极点零点满足 RH。

由 K4b 的 `norm_AQ_one_x_pow`，一般三点指数
`D = X^a(X−1)^b`（`gcd(m, a b (a+b)) = 1`）满足该输入，故得
`threePoint_general_zeta_zero_RH` 与临界线版本。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {m : ℕ}

/-- 参数化分子：`∏_{φ≠1}(1 + A_1(φ;D)u)`。 -/
noncomputable def LKpolyG (D : k[X]) : ℂ[X] :=
  ∏ φ ∈ sK (k := k) (m := m), (1 + C (AQ (kummerRes φ.1 D) 1) * X)

/-- **参数化分子零点**：每个 `‖A_1(φ)‖ = √q` 时 `‖u‖² = q⁻¹`。 -/
theorem LKpolyG_eval_zero_normSq {D : k[X]}
    (hnorm : ∀ φ ∈ sK (k := k) (m := m),
      ‖AQ (kummerRes φ.1 D) 1‖ = Real.sqrt (Fintype.card k))
    {u : ℂ} (h : (LKpolyG (k := k) (m := m) D).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  classical
  rw [LKpolyG] at h
  rw [Polynomial.eval_prod] at h
  rw [Finset.prod_eq_zero_iff] at h
  obtain ⟨φ, hφmem, hφ0⟩ := h
  simp only [eval_add, eval_one, eval_mul, eval_C, eval_X] at hφ0
  have hzero : AQ (kummerRes φ.1 D) 1 * u = -1 := by
    linear_combination hφ0
  have hnorm' : ‖AQ (kummerRes φ.1 D) 1‖ * ‖u‖ = 1 := by
    rw [← norm_mul, hzero, norm_neg, norm_one]
  have hqpos : (0 : ℝ) < Real.sqrt (Fintype.card k) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hna := hnorm φ hφmem
  have hu : ‖u‖ = 1 / Real.sqrt (Fintype.card k) := by
    rw [eq_div_iff hqpos.ne', mul_comm]
    rw [hna] at hnorm'
    exact hnorm'
  rw [hu, div_pow, one_pow, Real.sq_sqrt (by positivity), one_div]

/-- 参数化有理 ζ 形式。 -/
noncomputable def zetaFunG (D : k[X]) (u : ℂ) : ℂ :=
  (LKpolyG (k := k) (m := m) D).eval u / ((1 - u) * (1 - (Fintype.card k : ℂ) * u))

theorem zetaFunG_eq_zero_iff {D : k[X]} {u : ℂ} (hu : u ≠ 1)
    (huq : (Fintype.card k : ℂ) * u ≠ 1) :
    zetaFunG (k := k) (m := m) D u = 0 ↔
      (LKpolyG (k := k) (m := m) D).eval u = 0 := by
  unfold zetaFunG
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

/-- **参数化 ζ 形式 RH**。 -/
theorem zetaFunG_zero_RH {D : k[X]}
    (hnorm : ∀ φ ∈ sK (k := k) (m := m),
      ‖AQ (kummerRes φ.1 D) 1‖ = Real.sqrt (Fintype.card k))
    {u : ℂ} (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1)
    (hZ : zetaFunG (k := k) (m := m) D u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ :=
  LKpolyG_eval_zero_normSq hnorm ((zetaFunG_eq_zero_iff hu huq).mp hZ)

/-- **参数化 ζ 形式临界线**。 -/
theorem zetaFunG_critical_line {D : k[X]}
    (hnorm : ∀ φ ∈ sK (k := k) (m := m),
      ‖AQ (kummerRes φ.1 D) 1‖ = Real.sqrt (Fintype.card k))
    {u s : ℂ} (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1)
    (hZ : zetaFunG (k := k) (m := m) D u = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (zetaFunG_zero_RH hnorm hu huq hZ) hs

/-- 一般三点指数的模长输入。 -/
theorem threePoint_general_hnorm {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hca : Nat.Coprime m a) (hcb : Nat.Coprime m b) (hcab : Nat.Coprime m (a + b)) :
    ∀ φ ∈ sK (k := k) (m := m),
      ‖AQ (kummerRes φ.1 ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b)) 1‖
        = Real.sqrt (Fintype.card k) := by
  intro φ hφmem
  rw [sK, Finset.mem_erase] at hφmem
  obtain ⟨hne, -⟩ := hφmem
  have hφ1 : φ.1 ≠ 1 := fun h1 => hne (Subtype.ext h1)
  exact norm_AQ_one_x_pow φ.1 hφ1 φ.2 ha hb hca hcb hcab

/-- **一般三点指数族的 ζ 形式 RH**：`u` 为非极点零点 ⇒ `‖u‖² = q⁻¹`。 -/
theorem threePoint_general_zeta_zero_RH {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hca : Nat.Coprime m a) (hcb : Nat.Coprime m b) (hcab : Nat.Coprime m (a + b))
    {u : ℂ} (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1)
    (hZ : zetaFunG (k := k) (m := m)
      ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b) u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ :=
  zetaFunG_zero_RH (threePoint_general_hnorm ha hb hca hcb hcab) hu huq hZ

/-- **一般三点指数族的临界线**：`u = q^{-s}` 为非极点零点 ⇒ `Re s = 1/2`。 -/
theorem threePoint_general_critical_line {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hca : Nat.Coprime m a) (hcb : Nat.Coprime m b) (hcab : Nat.Coprime m (a + b))
    {u s : ℂ} (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1)
    (hZ : zetaFunG (k := k) (m := m)
      ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b) u = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 :=
  zetaFunG_critical_line (threePoint_general_hnorm ha hb hca hcb hcab) hu huq hZ hs

end Kummer
end FormalDerivativeRiemann
