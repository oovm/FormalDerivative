import FormalDerivativeRiemann.InverseRootBound
import FormalDerivativeRiemann.EvenCriticalLine

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 偶数次逆根模长上界与 RH（条件形式）

奇数次的上界链是

`Bombieri 仿射点数界 ⇒ 偶数层幂和界 ‖B_{2s}‖ ≤ (3g+2)q^s ⇒ ‖α‖ ≤ √q`。

本文件把同一条链搬到偶数次 `d = 2g+2`，唯一的外部输入是**偶数层 Bombieri 界**

`∀ s ≥ 1, ‖BQ (chiResC D) (2s)‖ ≤ (3g+4)·q^s`

（待 Stepanov/多项式方法偶数次版本）。在此输入下：

* `sum_alphaFam_pow_two_mul`：偶数次 Newton 幂和 `Σ_i (α_i²)^s = −B_{2s}`；
* `norm_alphaFam_le_sqrt_even`：`‖α‖ ≤ √q`；
* `normSq_LPoly_root_general_even`、`LPoly_critical_line_general_even`：
  `u ≠ 1` 的零点满足 `‖u‖² = q⁻¹`、`Re s = 1/2`。

结合 `EvenCriticalLine`（下界侧：`|A_{d−1}| = q^g` + 根 `1` 的重数）与
`LeadingGeneralEven`（首项系数），偶数次只剩这一条分析输入。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p m : ℕ} [Fact p.Prime] [CharP F p]

/-! ## 偶数次 Newton 幂和 -/

/-- **偶数次幂和**：`Σ_i (α_i²)^s = −B_{2s}`（`α_i` 为 `R_D` 的根）。 -/
theorem sum_alphaFam_pow_two_mul {D : F[X]} {d : ℕ} (hpos : 0 < D.natDegree)
    (hvan : ∀ n, d ≤ n → AQ (chiResC D) n = 0) (hd1 : 1 ≤ d) (s : ℕ) (hs : 1 ≤ s) :
    (∑ i : Fin (RPoly D d).roots.toList.length, (alphaFam D d i ^ 2) ^ s)
      = -BQ (chiResC D) (2 * s) := by
  rw [show (∑ i : Fin (RPoly D d).roots.toList.length, (alphaFam D d i ^ 2) ^ s)
      = ∑ i : Fin (RPoly D d).roots.toList.length, alphaFam D d i ^ (2 * s) from
    Finset.sum_congr rfl fun i _ => by rw [pow_mul]]
  rw [sum_alphaFam_pow D d (2 * s)]
  have h := sum_pow_roots_gen hpos hvan hd1 (2 * s - 1)
  rwa [Nat.sub_add_cancel (by omega)] at h

/-! ## 逆根模长上界 -/

/-- **偶数次逆根模长上界**（条件形式）：给定偶数层 Bombieri 界，则每个逆根
`‖α‖ ≤ √q`。 -/
theorem norm_alphaFam_le_sqrt_even {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 2) (hg : 1 ≤ g) (hsf : Squarefree D)
    (hb : ∀ s : ℕ, 1 ≤ s →
      ‖BQ (chiResC D) (2 * s)‖ ≤ (3 * g + 4 : ℝ) * (Fintype.card F : ℝ) ^ s) :
    ∀ i : Fin (RPoly D d).roots.toList.length,
      ‖alphaFam D d i‖ ≤ Real.sqrt (Fintype.card F) := by
  classical
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  have hev : Even d := ⟨g + 1, by omega⟩
  have hk : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    exact hp2
  obtain ⟨u, -, hcop, hchi⟩ := exists_witness_etaQ hev hD hd hd0 hsf hk
  have hvan : ∀ n, d ≤ n → AQ (chiResC D) n = 0 :=
    fun n hn => AQ_chiResC_eq_zero_of_witness hev hD hd hd0 hcop hchi hn
  have hpos : 0 < D.natDegree := by rw [hd]; omega
  have hcardPos : 0 < (RPoly D d).roots.toList.length := by
    rw [Multiset.length_toList, card_roots_RPoly hd1, hdg]
    omega
  haveI : Nonempty (Fin (RPoly D d).roots.toList.length) := ⟨⟨0, hcardPos⟩⟩
  refine norm_le_sqrt_of_even_powerSum_bound (α := alphaFam D d)
    (C := (3 * g + 4 : ℝ)) (Q := (Fintype.card F : ℝ)) (by positivity) (by positivity) ?_
  intro s hs
  rw [sum_alphaFam_pow_two_mul hpos hvan hd1 s hs, norm_neg]
  exact hb s hs

/-- 把 `Fin` 索引的逆根界转成根多重集上的逐项界。 -/
theorem forall_mem_roots_le_sqrt {D : F[X]} {d : ℕ}
    (hb : ∀ i : Fin (RPoly D d).roots.toList.length,
      ‖alphaFam D d i‖ ≤ Real.sqrt (Fintype.card F)) :
    ∀ a ∈ (RPoly D d).roots, ‖a‖ ≤ Real.sqrt (Fintype.card F) := by
  intro a ha
  obtain ⟨i, hi⟩ := List.get_of_mem (Multiset.mem_toList.mpr ha)
  rw [← hi]
  exact hb i

/-! ## 临界线（条件形式） -/

/-- **偶数次 RH（零点模长，条件形式）**：给定偶数层 Bombieri 界，
`u ≠ 1` 的零点满足 `‖u‖² = q⁻¹`。 -/
theorem normSq_LPoly_root_general_even {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 2) (hg : 1 ≤ g) (hsf : Squarefree D)
    (hb : ∀ s : ℕ, 1 ≤ s →
      ‖BQ (chiResC D) (2 * s)‖ ≤ (3 * g + 4 : ℝ) * (Fintype.card F : ℝ) ^ s)
    {u : ℂ} (hu : (LPoly D d).eval u = 0) (hu1 : u ≠ 1) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ :=
  LPoly_root_normSq_eq_even hp2 hD hd hdg hsf
    (forall_mem_roots_le_sqrt (norm_alphaFam_le_sqrt_even hp2 hD hd hdg hg hsf hb)) hu hu1

/-- **偶数次 RH（临界线，条件形式）**：`u ≠ 1` 的零点写作 `u = q^{-s}` 时 `Re s = 1/2`。 -/
theorem LPoly_critical_line_general_even {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 2) (hg : 1 ≤ g) (hsf : Squarefree D)
    (hb : ∀ s : ℕ, 1 ≤ s →
      ‖BQ (chiResC D) (2 * s)‖ ≤ (3 * g + 4 : ℝ) * (Fintype.card F : ℝ) ^ s)
    {u s : ℂ} (hu : (LPoly D d).eval u = 0) (hu1 : u ≠ 1)
    (hs : u = (Fintype.card F : ℂ) ^ (-s)) : s.re = 1 / 2 :=
  LPoly_critical_line_even hp2 hD hd hdg hsf
    (forall_mem_roots_le_sqrt (norm_alphaFam_le_sqrt_even hp2 hD hd hdg hg hsf hb)) hu hu1 hs

end FormalDerivativeRiemann
