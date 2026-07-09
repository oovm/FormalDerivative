import FormalDerivativeRiemann.KummerGeneralBaseChange
import FormalDerivativeRiemann.KummerGeneralCurveZeta

set_option maxHeartbeats 8000000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# 一般平方自由 Kummer 覆盖的 L 因子与 ζ-RH（逻辑块 S95）

在 S89–S91 的塔参数条件下，逐逆根已有 `‖α‖≤√q`。
S93 的首项基变换下降给出 `‖A_{d−1}‖=(√q)^{d−1}`，故所有逆根恰在临界线上。
本块去掉 S92 的底域分裂假设，并把真实曲线 ζ、指数级数闭式和有理零点式相接。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 逐根上界与首项乘积达到上界时，所有逆根模长恰为 `√q`。 -/
theorem LpolyGenR_root_normSq_of_norm_bounds {m d : ℕ} {D : F[X]}
    (hd1 : 1 ≤ d) (hd2 : 2 ≤ d) {φ : Xm F m}
    (hup : ∀ i, ‖alphaFamK φ D d i‖ ≤ Real.sqrt (Fintype.card F))
    (hlead : ‖AQ (kummerRes φ.1 D) (d - 1)‖
      = (Real.sqrt (Fintype.card F)) ^ (d - 1))
    {u : ℂ} (hu : (LpolyGenR φ D d).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  classical
  have hlen : (RpolyK φ D d).roots.toList.length = d - 1 := by
    rw [Multiset.length_toList, card_roots_RpolyK φ D hd1]
  haveI : Nonempty (Fin (RpolyK φ D d).roots.toList.length) :=
    ⟨⟨0, by rw [hlen]; exact Nat.sub_pos_of_lt hd2⟩⟩
  have hcardι : Fintype.card (Fin (RpolyK φ D d).roots.toList.length) = d - 1 := by
    rw [Fintype.card_fin, hlen]
  have hprod : ∏ i, ‖alphaFamK φ D d i‖
      = (Real.sqrt (Fintype.card F)) ^ Fintype.card
          (Fin (RpolyK φ D d).roots.toList.length) := by
    rw [prod_norm_alphaFamK, norm_roots_prod_K φ D hd1, hcardι, hlead]
  have hqpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  refine normSq_eq_inv_of_split_prod hqpos (alphaFamK φ D d) hup hprod ?_
  rw [← eval_eq_prod_alphaFamK φ D hd1 u]
  exact hu

/-- **任意平方自由首一 `D` 的一般 Kummer L 因子零点模长**。 -/
theorem LpolyGenR_root_normSq_coprime_of_BQ
    {m d g Ag s t : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hDmonic : D.Monic) (hD : D.natDegree = d) (hsf : Squarefree D)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1))
    (hcop : Nat.Coprime p m) (hL : 0 < Nat.totient m)
    (hs : s = Nat.totient m * t) (ht : 2 ≤ t)
    (hgpow : g ≤ p ^ (s - 2 * Nat.totient m))
    (hcard : Fintype.card F = p ^ (2 * s))
    {φ : Xm F m} (hφ1 : φ ≠ 1) {u : ℂ}
    (hu : (LpolyGenR φ D d).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  classical
  have hφ1val : φ.1 ≠ 1 := fun h => hφ1 (Subtype.ext h)
  have hup := norm_alphaFamK_le_sqrt_of_BQ_gen p hDmonic hD hd1 hco hm hg hg1 hAg
    hcop hL hs ht hgpow hcard hφ1
  have hd2 : 2 ≤ d := by
    by_contra h
    have hd1' : d = 1 := by omega
    rw [hd1', Nat.sub_self, mul_zero] at hg
    omega
  exact LpolyGenR_root_normSq_of_norm_bounds hd1 hd2 hup
    (norm_AQ_leading_of_squarefree_coprime p hDmonic hD hd1 hco (by omega) hsf hφ1) hu

/-- **任意平方自由首一 `D` 的临界线形式**。 -/
theorem LpolyGenR_critical_line_coprime_of_BQ
    {m d g Ag s t : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hDmonic : D.Monic) (hD : D.natDegree = d) (hsf : Squarefree D)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1))
    (hcop : Nat.Coprime p m) (hL : 0 < Nat.totient m)
    (hs : s = Nat.totient m * t) (ht : 2 ≤ t)
    (hgpow : g ≤ p ^ (s - 2 * Nat.totient m))
    (hcard : Fintype.card F = p ^ (2 * s))
    {φ : Xm F m} (hφ1 : φ ≠ 1) {u z : ℂ}
    (hu : (LpolyGenR φ D d).eval u = 0)
    (hz : u = (Fintype.card F : ℂ) ^ (-z)) : z.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (LpolyGenR_root_normSq_coprime_of_BQ p hDmonic hD hsf hd1 hco hm hg hg1 hAg
      hcop hL hs ht hgpow hcard hφ1 hu) hz

/-- **任意平方自由 `D` 的一般 Kummer ζ 零点模长**。 -/
theorem generalKummer_zeta_zero_RH
    {m d g Ag s t : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hDmonic : D.Monic) (hD : D.natDegree = d) (hsf : Squarefree D)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1))
    (hcop : Nat.Coprime p m) (hL : 0 < Nat.totient m)
    (hs : s = Nat.totient m * t) (ht : 2 ≤ t)
    (hgpow : g ≤ p ^ (s - 2 * Nat.totient m))
    (hcard : Fintype.card F = p ^ (2 * s))
    {u : ℂ} (hu : u ≠ 1) (huq : (Fintype.card F : ℂ) * u ≠ 1)
    (hZ : generalKummerZetaFun (k := F) m d D u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  have hprod := (generalKummerZetaFun_eq_zero_iff hu huq).mp hZ
  obtain ⟨φ, hφs, hφ0⟩ := Finset.prod_eq_zero_iff.mp hprod
  rw [sK, Finset.mem_erase] at hφs
  obtain ⟨hne, -⟩ := hφs
  have hφ1 : φ ≠ 1 := by
    intro h
    exact hne (Subtype.ext (congrArg Subtype.val h))
  exact LpolyGenR_root_normSq_coprime_of_BQ p hDmonic hD hsf hd1 hco hm hg hg1 hAg
    hcop hL hs ht hgpow hcard hφ1 hφ0

/-- **任意平方自由 `D` 的一般 Kummer ζ 临界线**。 -/
theorem generalKummer_zeta_critical_line
    {m d g Ag s t : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hDmonic : D.Monic) (hD : D.natDegree = d) (hsf : Squarefree D)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1))
    (hcop : Nat.Coprime p m) (hL : 0 < Nat.totient m)
    (hs : s = Nat.totient m * t) (ht : 2 ≤ t)
    (hgpow : g ≤ p ^ (s - 2 * Nat.totient m))
    (hcard : Fintype.card F = p ^ (2 * s))
    {u z : ℂ} (hu : u ≠ 1) (huq : (Fintype.card F : ℂ) * u ≠ 1)
    (hZ : generalKummerZetaFun (k := F) m d D u = 0)
    (hz : u = (Fintype.card F : ℂ) ^ (-z)) : z.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (generalKummer_zeta_zero_RH p hDmonic hD hsf hd1 hco hm hg hg1 hAg
      hcop hL hs ht hgpow hcard hu huq hZ) hz

/-- 任意平方自由 `D` 的参数 ζ 有理闭式。 -/
theorem ZKserG_eq_ratio_coprime (p : ℕ) [Fact p.Prime] [CharP F p]
    {m d : ℕ} {D : F[X]} (hDmonic : D.Monic) (hD : D.natDegree = d)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) :
    ZKserG (k := F) (m := m) D = ZratGenR (k := F) (m := m) D d := by
  have hDpos : 0 < D.natDegree := by rw [hD]; exact hd1
  refine ZKserG_eq_ratio_gen D hDpos hd1 ?_
  intro φ hφ n hn
  rw [sK, Finset.mem_erase] at hφ
  obtain ⟨hne, -⟩ := hφ
  have hφ1 : φ.1 ≠ 1 := fun h1 => hne (Subtype.ext h1)
  have hφm : φ.1 ^ m = 1 := by simpa [kummerSubgroup] using φ.2
  exact AQ_eq_zero_of_monic_of_coprime hφm hφ1 hco hDmonic hD hd1 hn

/-- **真实曲线 ζ 的有理乘积识别**：逐层点数桥 + AQ 消失 + 有理闭式。 -/
theorem kummerCurveZeta_eq_rat_coprime (p : ℕ) [Fact p.Prime] [CharP F p]
    {m d : ℕ} {D : F[X]} (hDmonic : D.Monic) (hD : D.natDegree = d)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d)
    (hm : m ∣ Fintype.card Fˣ) (hm0 : 0 < m) :
    kummerCurveZeta p m D = ZratGenR (k := F) (m := m) D d := by
  rw [kummerCurveZeta_eq_ZKserG p m D hm hm0,
    ZKserG_eq_ratio_coprime p hDmonic hD hd1 hco]

end Kummer
end FormalDerivativeRiemann
