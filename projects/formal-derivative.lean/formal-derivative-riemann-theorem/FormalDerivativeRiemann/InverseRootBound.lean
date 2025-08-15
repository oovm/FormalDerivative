import FormalDerivativeRiemann.LInverseRoots
import FormalDerivativeRiemann.HyperellipticTower
import FormalDerivativeRiemann.PowerSumRootBound
import Mathlib.Analysis.Complex.Basic

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 块 A 收尾：逆根模长上界 `‖α‖ ≤ √q`

`LInverseRoots` 把 `L_D(u) = Σ_{n<d} A_n u^n` 分解为 `∏_{α ∈ roots R_D}(1 − α u)`，
并证明幂和 `Σ_α α^{j+1} = −B_{j+1}`。本文件把它接到：
* `HyperellipticTower.BQ_two_mul_le_of_bombieri_gen`（偶数层 Bombieri 界
  `‖B_{2s}‖ ≤ (3g+2) q^s`）；
* `PowerSumRootBound.norm_le_sqrt_of_even_powerSum_bound`（偶数幂和增长 ⇒ 根模长界）。

得到**逆根模长上界** `‖α‖ ≤ √q`（`norm_alphaFam_le_sqrt`），从而 L 多项式的每个
复零点满足 `‖u‖ ≥ q^{-1/2}`（`LPoly_root_norm_ge`）——这是 Riemann 假设的一半
（“右半平面”一侧）。另一半 `‖α‖ ≥ √q` 需要首项系数 `A_{2g} = q^g`（块 B）。

另附 Vieta 乘积公式 `roots_prod_eq`：`∏_α α = (−1)^{d−1} A_{d−1}`，块 B 合流时
即得 `∏‖α‖ = q^g`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p m : ℕ} [Fact p.Prime] [CharP F p]

/-! ## 逆根族与幂和 -/

/-- 把多重集求和转成 `Fin` 索引求和：`Σ_{i < |s|} f (s[i]) = Σ_{a ∈ s} f a`。 -/
theorem list_sum_get_eq_multiset_sum (s : Multiset ℂ) (f : ℂ → ℂ) :
    (∑ i : Fin s.toList.length, f (s.toList.get i)) = (s.map f).sum := by
  rw [← List.sum_ofFn]
  rw [show (fun i : Fin s.toList.length => f (s.toList.get i))
      = f ∘ fun i : Fin s.toList.length => s.toList.get i from rfl,
    ← List.map_ofFn, List.ofFn_get]
  conv_rhs => rw [← Multiset.coe_toList (s := s)]
  rw [Multiset.map_coe]
  simp

/-- 逆根族：`R_D` 的根多重集按列表索引。 -/
noncomputable def alphaFam (D : F[X]) (d : ℕ) : Fin (RPoly D d).roots.toList.length → ℂ :=
  fun i => (RPoly D d).roots.toList.get i

/-- `Fin` 索引的幂和等于多重集幂和。 -/
theorem sum_alphaFam_pow (D : F[X]) (d n : ℕ) :
    (∑ i : Fin (RPoly D d).roots.toList.length, alphaFam D d i ^ n)
      = ((RPoly D d).roots.map fun a => a ^ n).sum :=
  list_sum_get_eq_multiset_sum _ _

/-! ## 偶数层 Bombieri 界 ⇒ 偶数幂和界 -/

/-- 偶数幂和界：`‖Σ_i (α_i²)^s‖ = ‖B_{2s}‖ ≤ (3g+2) q^s`。 -/
theorem norm_powerSum_alphaFam_le {f : F[X]} {d g : ℕ} (hp2 : p ≠ 2)
    (hD : f.Monic) (hfdeg : f.natDegree = d) (hdg : d = 2 * g + 1)
    (hcardF : Fintype.card F = p ^ m) (hq : 2 * g + 2 ≤ Fintype.card F) (s : ℕ) (hs : 1 ≤ s) :
    ‖∑ i : Fin (RPoly f d).roots.toList.length, (alphaFam f d i ^ 2) ^ s‖
      ≤ (3 * g + 2 : ℝ) * (Fintype.card F : ℝ) ^ s := by
  have hd1 : 1 ≤ d := by omega
  have hod : Odd d := ⟨g, by omega⟩
  have h1 : (∑ i : Fin (RPoly f d).roots.toList.length, (alphaFam f d i ^ 2) ^ s)
      = ((RPoly f d).roots.map fun a => a ^ (2 * s)).sum := by
    rw [show (∑ i : Fin (RPoly f d).roots.toList.length, (alphaFam f d i ^ 2) ^ s)
        = ∑ i : Fin (RPoly f d).roots.toList.length, alphaFam f d i ^ (2 * s) from
      Finset.sum_congr rfl fun i _ => by rw [pow_mul]]
    exact sum_alphaFam_pow f d (2 * s)
  rw [h1]
  have h2 := sum_pow_roots hp2 hD hfdeg hod hd1 (2 * s - 1)
  rw [Nat.sub_add_cancel (by omega)] at h2
  rw [h2, norm_neg]
  exact BQ_two_mul_le_of_bombieri_gen hp2 hcardF hfdeg hdg hq s hs

/-- **逆根模长上界**：`‖α‖ ≤ √q`（`g ≥ 1`）。 -/
theorem norm_alphaFam_le_sqrt {f : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : f.Monic)
    (hfdeg : f.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g)
    (hcardF : Fintype.card F = p ^ m) (hq : 2 * g + 2 ≤ Fintype.card F) :
    ∀ i : Fin (RPoly f d).roots.toList.length,
      ‖alphaFam f d i‖ ≤ Real.sqrt (Fintype.card F) := by
  have hd1 : 1 ≤ d := by omega
  have hcardPos : 0 < (RPoly f d).roots.toList.length := by
    rw [Multiset.length_toList, card_roots_RPoly hd1, hdg]
    omega
  haveI : Nonempty (Fin (RPoly f d).roots.toList.length) := ⟨⟨0, hcardPos⟩⟩
  refine norm_le_sqrt_of_even_powerSum_bound (ι := Fin (RPoly f d).roots.toList.length)
    (α := alphaFam f d) (C := (3 * g + 2 : ℝ)) (Q := (Fintype.card F : ℝ))
    (by positivity) (by positivity) ?_
  intro s hs
  exact norm_powerSum_alphaFam_le hp2 hD hfdeg hdg hcardF hq s hs

/-! ## 阈值形式：去掉 `2g+2 ≤ #F` -/

/-- 偶数幂和界（阈值 `S` 版本）：`s ≥ S` 且 `2g+2 ≤ p^(m*S)` 时
`‖Σ_i (α_i²)^s‖ ≤ (3g+2) q^s`。 -/
theorem norm_powerSum_alphaFam_le_eventual {f : F[X]} {d g S : ℕ} (hp2 : p ≠ 2)
    (hD : f.Monic) (hfdeg : f.natDegree = d) (hdg : d = 2 * g + 1)
    (hcardF : Fintype.card F = p ^ m) (hT : 2 * g + 2 ≤ p ^ (m * S))
    (s : ℕ) (hs : S ≤ s) (hs1 : 1 ≤ s) :
    ‖∑ i : Fin (RPoly f d).roots.toList.length, (alphaFam f d i ^ 2) ^ s‖
      ≤ (3 * g + 2 : ℝ) * (Fintype.card F : ℝ) ^ s := by
  have hd1 : 1 ≤ d := by omega
  have hod : Odd d := ⟨g, by omega⟩
  have h1 : (∑ i : Fin (RPoly f d).roots.toList.length, (alphaFam f d i ^ 2) ^ s)
      = ((RPoly f d).roots.map fun a => a ^ (2 * s)).sum := by
    rw [show (∑ i : Fin (RPoly f d).roots.toList.length, (alphaFam f d i ^ 2) ^ s)
        = ∑ i : Fin (RPoly f d).roots.toList.length, alphaFam f d i ^ (2 * s) from
      Finset.sum_congr rfl fun i _ => by rw [pow_mul]]
    exact sum_alphaFam_pow f d (2 * s)
  rw [h1]
  have h2 := sum_pow_roots hp2 hD hfdeg hod hd1 (2 * s - 1)
  rw [Nat.sub_add_cancel (by omega)] at h2
  rw [h2, norm_neg]
  exact BQ_two_mul_le_of_bombieri_gen_eventual hp2 hcardF hfdeg hdg hT hs hs1

/-- **逆根模长上界（无域大小限制）**：`‖α‖ ≤ √q`（`g ≥ 1`）。

阈值取 `S = 2g+2`：`p^(m·S) = (#F)^S ≥ 2^S ≥ S`，故 Bombieri 界总可用。 -/
theorem norm_alphaFam_le_sqrt_uncond {f : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : f.Monic)
    (hfdeg : f.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g)
    (hcardF : Fintype.card F = p ^ m) :
    ∀ i : Fin (RPoly f d).roots.toList.length,
      ‖alphaFam f d i‖ ≤ Real.sqrt (Fintype.card F) := by
  have hcardPos : 0 < (RPoly f d).roots.toList.length := by
    have hd1 : 1 ≤ d := by omega
    rw [Multiset.length_toList, card_roots_RPoly hd1, hdg]
    omega
  haveI : Nonempty (Fin (RPoly f d).roots.toList.length) := ⟨⟨0, hcardPos⟩⟩
  have hT : 2 * g + 2 ≤ p ^ (m * (2 * g + 2)) := by
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have h1 : p ^ (m * (2 * g + 2)) = Fintype.card F ^ (2 * g + 2) := by
      rw [hcardF, pow_mul]
    rw [h1]
    calc 2 * g + 2 ≤ 2 ^ (2 * g + 2) := (Nat.lt_two_pow_self (n := 2 * g + 2)).le
      _ ≤ Fintype.card F ^ (2 * g + 2) := Nat.pow_le_pow_left hq2 _
  refine norm_le_sqrt_of_eventual_even_powerSum_bound (α := alphaFam f d)
    (C := (3 * g + 2 : ℝ)) (Q := (Fintype.card F : ℝ)) (S := 2 * g + 2)
    (by omega) ?_ ?_ ?_
  · positivity
  · positivity
  · intro s hs
    exact norm_powerSum_alphaFam_le_eventual hp2 hD hfdeg hdg hcardF hT s hs (by omega)

/-! ## L 多项式的零点：`‖u‖ ≥ q^{-1/2}` -/

/-- `L_D(u)` 在 `u` 处的值等于 `∏_α (1 − α u)`。 -/
theorem LPoly_eval_eq_prod {f : F[X]} {d : ℕ} (hd1 : 1 ≤ d) (u : ℂ) :
    (LPoly f d).eval u = ((RPoly f d).roots.map fun a => 1 - a * u).prod := by
  rw [LPoly_eq_prod_roots hd1, Polynomial.eval_multiset_prod, Multiset.map_map,
    show (Polynomial.eval u ∘ fun a => 1 - Polynomial.C a * Polynomial.X)
        = fun a => 1 - a * u from by
      funext a
      simp]

/-- **零点模长下界**：`L_D` 的每个复零点满足 `‖u‖ ≥ q^{-1/2}`。 -/
theorem LPoly_root_norm_ge {f : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : f.Monic)
    (hfdeg : f.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g)
    (hcardF : Fintype.card F = p ^ m)
    {u : ℂ} (hu : (LPoly f d).eval u = 0) :
    (Real.sqrt (Fintype.card F))⁻¹ ≤ ‖u‖ := by
  have hd1 : 1 ≤ d := by omega
  have hb := norm_alphaFam_le_sqrt_uncond hp2 hD hfdeg hdg hg hcardF
  rw [LPoly_eval_eq_prod hd1] at hu
  obtain ⟨a, ha, hx0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hu)
  -- `a` 是某个逆根：把它认成 `alphaFam f d i`
  obtain ⟨i, hi⟩ := List.get_of_mem (Multiset.mem_toList.mpr ha)
  have hba : ‖a‖ ≤ Real.sqrt (Fintype.card F) := by
    rw [← hi]
    exact hb i
  have hne : a ≠ 0 := by
    intro h
    rw [h, zero_mul, sub_zero] at hx0
    exact one_ne_zero hx0
  have hmul : a * u = 1 := by linear_combination -hx0
  have hu' : u = a⁻¹ := (inv_eq_of_mul_eq_one_right hmul).symm
  have hqpos : (0 : ℝ) < Real.sqrt (Fintype.card F) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hnn : (0 : ℝ) < ‖a‖ := norm_pos_iff.mpr hne
  rw [hu', norm_inv]
  exact (inv_le_inv₀ hqpos hnn).mpr hba

/-! ## Vieta：逆根的乘积 -/

/-- **Vieta 乘积公式**：`∏_α α = (−1)^{d−1} A_{d−1}`。 -/
theorem roots_prod_eq {f : F[X]} {d : ℕ} (hd1 : 1 ≤ d) :
    (RPoly f d).roots.prod = (-1) ^ (d - 1) * AQ (chiResC f) (d - 1) := by
  have hR : RPoly f d
      = ((RPoly f d).roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_RPoly hd1)
      (by rw [card_roots_RPoly hd1, natDegree_RPoly hd1])).symm
  have h0 : (RPoly f d).eval 0 = AQ (chiResC f) (d - 1) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_RPoly hd1 (Nat.zero_le _), Nat.sub_zero]
  rw [hR, Polynomial.eval_multiset_prod, Multiset.map_map] at h0
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    zero_sub] at h0
  rw [Multiset.prod_map_neg, card_roots_RPoly hd1] at h0
  have hsign : ((-1 : ℂ) ^ (d - 1)) * ((-1 : ℂ) ^ (d - 1)) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨d - 1, by ring⟩
  have h1 := congrArg (fun x : ℂ => (-1 : ℂ) ^ (d - 1) * x) h0
  simp only [← mul_assoc, hsign, one_mul] at h1
  exact h1

end FormalDerivativeRiemann
