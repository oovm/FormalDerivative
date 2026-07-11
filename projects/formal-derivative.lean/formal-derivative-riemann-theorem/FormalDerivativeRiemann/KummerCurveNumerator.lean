import FormalDerivativeRiemann.KummerGeneralAllQ

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 真实 Kummer 曲线 ζ 的显式多项式分子（逻辑块 S99）

当 `m∣q−1` 且 `gcd(m,d)=1` 时，`kummerCurveZeta` 已等于 `ZratGenR`。
这里把有限乘积中的 `LserGenR` 全部换成多项式 `LpolyGenR`，得到
`kummerCurveZeta = P(u)·(1−u)⁻¹·(1−qu)⁻¹` 的幂级数恒等式。

`P` 是实际分子；其复零点可直接用 `Polynomial.eval` 讨论，无需对形式
幂级数作收敛代入。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 所有非平凡底域特征 L 多项式的乘积。 -/
noncomputable def generalKummerNumPoly (m d : ℕ) (D : F[X]) : ℂ[X] :=
  ∏ φ ∈ sK (k := F) (m := m), LpolyGenR φ D d

/-- `ZratGenR` 的有限 L 乘积等于上述多项式的幂级数嵌入。 -/
theorem LKserGenR_eq_coe_numPoly {m d : ℕ} {D : F[X]}
    (hvan : ∀ φ ∈ sK (k := F) (m := m), ∀ n : ℕ, d ≤ n →
      AQ (kummerRes φ.1 D) n = 0) :
    LKserGenR (k := F) (m := m) D d
      = (generalKummerNumPoly m d D : ℂ⟦X⟧) := by
  rw [LKserGenR, generalKummerNumPoly]
  have hcoe : ∀ φ ∈ sK (k := F) (m := m), LserGenR φ D d = (LpolyGenR φ D d : ℂ⟦X⟧) :=
    fun φ _ => rfl
  rw [Finset.prod_congr rfl hcoe]
  let f : ℂ[X] →+* ℂ⟦X⟧ :=
    { toFun := fun P => (P : ℂ⟦X⟧)
      map_one' := by simp
      map_mul' := fun P Q => by exact_mod_cast Polynomial.coe_mul P Q
      map_zero' := by simp
      map_add' := fun P Q => by exact_mod_cast Polynomial.coe_add P Q }
  exact (map_prod f (fun φ => LpolyGenR φ D d) sK).symm

/-- **真实曲线 ζ = 显式分子 × 两个几何分母**。 -/
theorem kummerCurveZeta_eq_numPoly_mul_geom
    (p : ℕ) [Fact p.Prime] [CharP F p]
    {m d : ℕ} {D : F[X]} (hDmonic : D.Monic) (hD : D.natDegree = d)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d)
    (hm : m ∣ Fintype.card Fˣ) (hm0 : 0 < m) :
    kummerCurveZeta p m D
      = (generalKummerNumPoly m d D : ℂ⟦X⟧)
        * geomOne * geomGeom (Fintype.card F : ℂ) := by
  rw [kummerCurveZeta_eq_rat_coprime p hDmonic hD hd1 hco hm hm0,
    ZratGenR, LKserGenR_eq_coe_numPoly]
  intro φ hφ n hn
  rw [sK, Finset.mem_erase] at hφ
  obtain ⟨hne, -⟩ := hφ
  have hφ1 : φ.1 ≠ 1 := fun h1 => hne (Subtype.ext h1)
  have hφm : φ.1 ^ m = 1 := by simpa [kummerSubgroup] using φ.2
  exact AQ_eq_zero_of_monic_of_coprime hφm hφ1 hco hDmonic hD hd1 hn

/-- **真实曲线 ζ 分子的零点模长**（特定塔参数、`m∣q−1`）。 -/
theorem kummerCurve_numPoly_zero_RH
    {m d g Ag s t : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hDmonic : D.Monic) (hD : D.natDegree = d) (hsf : Squarefree D)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1)) (hcop : Nat.Coprime p m)
    (hL : 0 < Nat.totient m) (hs : s = Nat.totient m * t) (ht : 2 ≤ t)
    (hgpow : g ≤ p ^ (s - 2 * Nat.totient m))
    (hcard : Fintype.card F = p ^ (2 * s))
    (_hmq : m ∣ Fintype.card Fˣ) {u : ℂ}
    (hu : (generalKummerNumPoly m d D).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  rw [generalKummerNumPoly, Polynomial.eval_prod] at hu
  obtain ⟨φ, hφs, hφ0⟩ := Finset.prod_eq_zero_iff.mp hu
  rw [sK, Finset.mem_erase] at hφs
  obtain ⟨hne, -⟩ := hφs
  have hφ1 : φ ≠ 1 := by
    intro h
    exact hne (Subtype.ext (congrArg Subtype.val h))
  exact LpolyGenR_root_normSq_coprime_of_BQ p hDmonic hD hsf hd1 hco hm hg hg1 hAg
    hcop hL hs ht hgpow hcard hφ1 hφ0

/-- **真实曲线 ζ 分子的临界线形式**。 -/
theorem kummerCurve_numPoly_critical_line
    {m d g Ag s t : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hDmonic : D.Monic) (hD : D.natDegree = d) (hsf : Squarefree D)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1)) (hcop : Nat.Coprime p m)
    (hL : 0 < Nat.totient m) (hs : s = Nat.totient m * t) (ht : 2 ≤ t)
    (hgpow : g ≤ p ^ (s - 2 * Nat.totient m))
    (hcard : Fintype.card F = p ^ (2 * s))
    (_hmq : m ∣ Fintype.card Fˣ) {u z : ℂ}
    (hu : (generalKummerNumPoly m d D).eval u = 0)
    (hz : u = (Fintype.card F : ℂ) ^ (-z)) : z.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (kummerCurve_numPoly_zero_RH p hDmonic hD hsf hd1 hco hm hg hg1 hAg
      hcop hL hs ht hgpow hcard _hmq hu) hz

/-- 分子在复点 `u` 为零当且仅当某个非平凡 L 因子为零。 -/
theorem eval_generalKummerNumPoly_eq_zero_iff {m d : ℕ} {D : F[X]} {u : ℂ} :
    (generalKummerNumPoly m d D).eval u = 0
      ↔ ∃ φ ∈ sK (k := F) (m := m), (LpolyGenR φ D d).eval u = 0 := by
  rw [generalKummerNumPoly, Polynomial.eval_prod]
  simp only [Finset.prod_eq_zero_iff]

end Kummer
end FormalDerivativeRiemann
