import FormalDerivativeRiemann.SplitExist

set_option maxHeartbeats 4000000
set_option autoImplicit false

/-!
# 一般函数域 Riemann 假设（超椭圆族，无条件）

块 B 合流后的最终装配。设 `F` 是奇特征有限域，`D ∈ F[X]` 首一、**平方自由**、
`deg D = 2g+1`（`g ≥ 1`）。则 `L_D(u) = Σ_{n<d} A_n u^n` 的每个复零点 `u` 满足

* `‖u‖² = q⁻¹`（`normSq_LPoly_root_general`）；
* 写作 `u = q^{-s}` 时 `Re s = 1/2`（`LPoly_critical_line_general`）。

证明链：

* 上界 `‖α‖ ≤ √q`（`InverseRootBound.norm_alphaFam_le_sqrt_uncond`，
  Bombieri 界的阈值形式：取第 `2g+2` 层，阈值 `2g+2 ≤ q^{2g+2}` 自动成立，
  故对域大小无限制）；
* 下界 `‖α‖ ≥ √q`（`SplitExist.norm_AQ_leading_of_squarefree`，
  分裂域 + 常域塔 + 幂和决定 L）；
* 两者合成 Vieta 乘积的等号（`CriticalLineGen.LPoly_root_normSq_eq`）。

即：**一般函数域（超椭圆族）的 Riemann 假设在 `F_1` + 形式导数框架下成立**，
对任意奇特征有限域（含 `q = 3, 5, …` 等小域）无条件成立。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p m : ℕ} [Fact p.Prime] [CharP F p]

/-- 有限域是 `p` 的幂次大小（`p` 为特征）。 -/
theorem exists_card_eq_prime_pow (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ m' : ℕ, Fintype.card F = p ^ m' := by
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  refine ⟨Module.finrank (ZMod p) F, ?_⟩
  rw [Module.card_eq_pow_finrank (K := ZMod p) (V := F), ZMod.card]

/-- **一般函数域 RH（根模长形式，无条件）**：
`L_D` 的每个复零点满足 `‖u‖² = q⁻¹`。 -/
theorem normSq_LPoly_root_general {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hfdeg : D.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g)
    (hsf : Squarefree D)
    {u : ℂ} (hu : (LPoly D d).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  obtain ⟨m', hm'⟩ := exists_card_eq_prime_pow (F := F) (p := p)
  have hA : (Real.sqrt (Fintype.card F)) ^ (2 * g) ≤ ‖AQ (chiResC D) (d - 1)‖ := by
    rw [norm_AQ_leading_of_squarefree hp2 hD hfdeg hdg hg hsf]
    rw [show Real.sqrt (Fintype.card F) ^ (2 * g) = (Fintype.card F : ℝ) ^ g from by
      rw [pow_mul, Real.sq_sqrt (by positivity)]]
  exact LPoly_root_normSq_eq hp2 hD hfdeg hdg hg hm' (by rwa [norm_roots_prod_eq (by omega)]) hu

/-- **一般函数域 Riemann 假设（临界线形式，无条件）**：
若 `u = q^{-s}` 是 `L_D` 的零点，则 `Re s = 1/2`。 -/
theorem LPoly_critical_line_general {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hfdeg : D.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g)
    (hsf : Squarefree D)
    {u s : ℂ} (hu : (LPoly D d).eval u = 0)
    (hs : u = (Fintype.card F : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  obtain ⟨m', hm'⟩ := exists_card_eq_prime_pow (F := F) (p := p)
  have hA : (Real.sqrt (Fintype.card F)) ^ (2 * g) ≤ ‖AQ (chiResC D) (d - 1)‖ := by
    rw [norm_AQ_leading_of_squarefree hp2 hD hfdeg hdg hg hsf]
    rw [show Real.sqrt (Fintype.card F) ^ (2 * g) = (Fintype.card F : ℝ) ^ g from by
      rw [pow_mul, Real.sq_sqrt (by positivity)]]
  exact LPoly_critical_line_of_AQ hp2 hD hfdeg hdg hg hm' hA hu hs

end FormalDerivativeRiemann

