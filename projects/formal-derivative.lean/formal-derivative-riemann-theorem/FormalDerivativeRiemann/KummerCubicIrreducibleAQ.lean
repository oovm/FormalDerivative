import FormalDerivativeRiemann.KummerNormOrthogonality
import FormalDerivativeRiemann.KummerCubicSplitJacobi
import FormalDerivativeRiemann.PolyQuadraticCharacter
import FormalDerivativeRiemann.GeneralCubicBaseChange
import FormalDerivativeRiemann.GeneralCubicEuler
import Mathlib.FieldTheory.Finite.Extension

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 不可约三次模的 Euler 系数消失（逻辑块 S5d-1）

S5c-2 的二次 L 闭式需要输入 `A_n = 0 (n ≥ 3)`。分裂三次由 S2 给出；
本文件处理**不可约**三次 `D`：不把 `D` 基变换到分裂域，而是把
`degreeLT k 3 ≅ K = F_{q³}`（`r ↦ r(α)`，`α` 为 `D` 的一根）与

`N_{K/k}(r(α)) = Res(D, r)`

结合，把外层结式和化为 S5d-0 的范数特征正交性
`Σ_{x∈K} φ(N x) = 0`。随后照搬 `sum_quadChar_resultant_eq_zero` 的
`(r, h)` 参数化（`resultant_add_mul_of_monic`）得到

`AQ (kummerRes φ D) n = 0`（`n ≥ 3`）。

配合 S5c-2a，这给出**任意**首一三次 `D`（分裂或不可约）的二次 L zeta 闭式。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-! ## `φ ∘ N` 的零延拓与 `kummerChar` 一致 -/

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-- **`φ ∘ N` 等于 `kummerChar` 复合范数**（两者都是零延拓）。 -/
theorem kummerNormChar_apply (φ : MulChar kˣ ℂ) (x : K) :
    kummerNormChar (k := k) (K := K) φ x = kummerChar φ (Algebra.norm k x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [kummerNormChar, MulChar.ofUnitHom]
  · obtain ⟨u, rfl⟩ := isUnit_iff_ne_zero.mpr hx
    rw [kummerNormChar_apply_unit]
    exact (kummerChar_apply_unit φ (Units.map (Algebra.norm k) u)).symm

/-! ## 外层结式和的消失 -/

/-- **`degreeLT` 结式和为零**：`D` 首一不可约三次、`α ∈ K` 是 `D` 的根、
`#K = q³`、`φ³ = 1` 非平凡，则

`Σ_{deg r < 3} φ(Res(D, r)) = 0`。

证明：`r ↦ r(α)` 是 `degreeLT k 3 ≃ K`（单射由 `deg r < 3 = deg minpoly`，
基数相等得满射），`N(r(α)) = Res(D, r)`（`norm_aeval_resultant`），
再用 `Σ_{x∈K} φ(N x) = 0`（S5d-0）。 -/
theorem sum_degreeLT_resultant_cubic_eq_zero [PerfectField k]
    {D : k[X]} (hD : D.Monic) (hirr : Irreducible D) (hdeg : D.natDegree = 3)
    (hcard : Fintype.card K = Fintype.card k ^ 3)
    (a : K) (ha : Polynomial.aeval a D = 0)
    (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1) :
    (∑ r : Polynomial.degreeLT k 3,
        kummerChar φ (Polynomial.resultant D r.1)) = 0 := by
  classical
  have hmin : minpoly k a = D := (minpoly.eq_of_irreducible_of_monic hirr ha hD).symm
  have hfin : Module.finrank k K = 3 := finrank_eq_of_card_pow hcard
  have hnat : (minpoly k a).natDegree = 3 := by rw [hmin, hdeg]
  -- 逐项：`φ(Res(D,r)) = χ(r(α))`
  have hterm : ∀ r : Polynomial.degreeLT k 3,
      kummerChar φ (Polynomial.resultant D r.1)
        = kummerNormChar (k := k) (K := K) φ (aeval a r.1) := by
    intro r
    have hnorm := norm_aeval_resultant (k := k) (K := K) 3 hfin a r.1
    rw [hnat, hmin] at hnorm
    have hcongr : Polynomial.resultant D r.1 3 r.1.natDegree
        = Polynomial.resultant D r.1 := by
      rw [show Polynomial.resultant D r.1
          = Polynomial.resultant D r.1 D.natDegree r.1.natDegree from rfl, hdeg]
    rw [hcongr, show 3 / 3 = 1 from rfl, pow_one] at hnorm
    rw [kummerNormChar_apply, ← hnorm]
  -- 单射：`r ↦ r(α)`
  have hnat_lt : ∀ r : Polynomial.degreeLT k 3, r.1.natDegree < 3 := by
    intro r
    rcases eq_or_ne r.1 0 with h0 | h0
    · rw [h0, Polynomial.natDegree_zero]
      norm_num
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
        (Polynomial.mem_degreeLT.mp r.2)
  have hinj : Function.Injective (fun r : Polynomial.degreeLT k 3 => aeval a r.1) := by
    intro r r' hrr
    have hrr' : Polynomial.aeval a r.1 = Polynomial.aeval a r'.1 := hrr
    by_contra hne
    have hdiff : r.1 - r'.1 ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
    have haeval : Polynomial.aeval a (r.1 - r'.1) = 0 := by
      rw [Polynomial.aeval_sub, hrr', sub_self]
    have hdvd : D ∣ r.1 - r'.1 := by
      rw [← hmin]
      exact minpoly.dvd k a haeval
    have hle : D.natDegree ≤ (r.1 - r'.1).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hdiff
    have hlt : (r.1 - r'.1).natDegree < 3 := by
      have h1 : (r.1 - r'.1).natDegree ≤ max r.1.natDegree r'.1.natDegree :=
        Polynomial.natDegree_sub_le _ _
      have h2 := hnat_lt r
      have h3 := hnat_lt r'
      omega
    rw [hdeg] at hle
    omega
  have hbij : Function.Bijective (fun r : Polynomial.degreeLT k 3 => aeval a r.1) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by
      rw [Param.card_degreeLT, hcard]⟩
  let e : Polynomial.degreeLT k 3 ≃ K := Equiv.ofBijective _ hbij
  calc (∑ r : Polynomial.degreeLT k 3, kummerChar φ (Polynomial.resultant D r.1))
      = ∑ r : Polynomial.degreeLT k 3, kummerNormChar (k := k) (K := K) φ (aeval a r.1) :=
        Finset.sum_congr rfl (fun r _ => hterm r)
    _ = ∑ x : K, kummerNormChar (k := k) (K := K) φ x :=
        Fintype.sum_equiv e _ _ (fun r => rfl)
    _ = 0 := sum_kummerNormChar_eq_zero φ hφ1

/-! ## 不可约三次的 `A_n` 消失 -/

variable {p : ℕ} [Fact p.Prime] [CharP k p]

include p

/-- **不可约三次模的 Euler 系数消失**：`D` 首一不可约、`deg D = 3`、
`φ³ = 1` 非平凡，则 `A_n = 0`（`n ≥ 3`）。

证明把 `AQ` 的和按 `monicParamEquiv` 分解为
`r ∈ degreeLT k 3` 与首一 `n−3` 次多项式，结式对 `D·h` 不变，
外层和由 `sum_degreeLT_resultant_cubic_eq_zero` 消失。 -/
theorem AQ_cubic_irreducible_eq_zero {D : k[X]} (hD : D.Monic) (hirr : Irreducible D)
    (hdeg : D.natDegree = 3) (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1) (hφ3 : φ ^ 3 = 1)
    {n : ℕ} (hn : 3 ≤ n) :
    AQ (kummerRes φ D) n = 0 := by
  classical
  haveI : Fintype (FiniteField.Extension k p 3) := Fintype.ofFinite _
  haveI : DecidableEq (FiniteField.Extension k p 3) := Classical.decEq _
  have hcard : Fintype.card (FiniteField.Extension k p 3) = Fintype.card k ^ 3 := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  obtain ⟨a, b, c, hab, hac, hbc, hfac⟩ :=
    exists_roots_cubic (k := k) (K := FiniteField.Extension k p 3) hcard hD hirr hdeg
  have ha : Polynomial.aeval a D = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hfac]
    simp
  have hS := sum_degreeLT_resultant_cubic_eq_zero
    (K := FiniteField.Extension k p 3) hD hirr hdeg hcard a ha φ hφ1
  -- 把 `kummerRes` 的和化为 `Res(D, ·)`（相差 `φ(−1)=1` 的符号）
  have hAQ' : AQ (kummerRes φ D) n
      = ∑ f ∈ monicFinsetQ (k := k) n,
          kummerChar φ (Polynomial.resultant D f) := by
    rw [AQ]
    refine Finset.sum_congr rfl (fun f hf => ?_)
    obtain ⟨hfm, hfd⟩ := mem_monicFinsetQ.mp hf
    have hsign : kummerChar φ ((-1 : k) ^ (n * 3)) = 1 := by
      rw [map_pow, kummerChar_neg_one_eq_one_of_pow_three hφ3, one_pow]
    have hres : Polynomial.resultant f D
        = (-1 : k) ^ (n * 3) * Polynomial.resultant D f := by
      have h1 : Polynomial.resultant f D = Polynomial.resultant f D n 3 := by
        rw [show Polynomial.resultant f D
            = Polynomial.resultant f D f.natDegree D.natDegree from rfl, hfd, hdeg]
      have h2 : Polynomial.resultant D f 3 n = Polynomial.resultant D f := by
        rw [show Polynomial.resultant D f
            = Polynomial.resultant D f D.natDegree f.natDegree from rfl, hdeg, hfd]
      rw [h1, Polynomial.resultant_comm f D n 3, h2]
    calc kummerRes φ D f
        = kummerChar φ (Polynomial.resultant f D) := rfl
      _ = kummerChar φ ((-1 : k) ^ (n * 3) * Polynomial.resultant D f) := by rw [hres]
      _ = kummerChar φ ((-1 : k) ^ (n * 3)) * kummerChar φ (Polynomial.resultant D f) :=
            map_mul _ _ _
      _ = kummerChar φ (Polynomial.resultant D f) := by rw [hsign, one_mul]
  rw [hAQ', sum_monicFinsetQ n]
  -- 参数化：`f = r + D·h`
  have hchange : (∑ f : {f : k[X] // f.Monic ∧ f.natDegree = n},
        kummerChar φ (Polynomial.resultant D f.1))
      = ∑ q : Polynomial.degreeLT k 3 × {h : k[X] // h.Monic ∧ h.natDegree = n - 3},
          kummerChar φ (Polynomial.resultant D (q.1.1 + D * q.2.1)) := by
    have h := Fintype.sum_equiv (monicParamEquiv hD hdeg (by norm_num : 1 ≤ 3) hn).symm
      (fun q : Polynomial.degreeLT k 3 × {h : k[X] // h.Monic ∧ h.natDegree = n - 3} =>
        kummerChar φ (Polynomial.resultant D (q.1.1 + D * q.2.1)))
      (fun f : {f : k[X] // f.Monic ∧ f.natDegree = n} =>
        kummerChar φ (Polynomial.resultant D f.1)) (fun q => rfl)
    exact h.symm
  have hinner : ∀ r : Polynomial.degreeLT k 3,
      (∑ h : {h : k[X] // h.Monic ∧ h.natDegree = n - 3},
        kummerChar φ (Polynomial.resultant D (r.1 + D * h.1)))
      = (Fintype.card k ^ (n - 3)) * kummerChar φ (Polynomial.resultant D r.1) := by
    intro r
    have hr : r.1.natDegree < 3 := by
      rcases eq_or_ne r.1 0 with h0 | h0
      · rw [h0, Polynomial.natDegree_zero]
        norm_num
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (Polynomial.mem_degreeLT.mp r.2)
    have hconst : ∀ h : {h : k[X] // h.Monic ∧ h.natDegree = n - 3},
        kummerChar φ (Polynomial.resultant D (r.1 + D * h.1))
          = kummerChar φ (Polynomial.resultant D r.1) := by
      intro h
      rw [resultant_add_mul_of_monic hD hdeg hr h.2.1.ne_zero]
    rw [Finset.sum_congr rfl (fun h _ => hconst h)]
    simp only [Finset.sum_const, Finset.card_univ, card_monic_natDegree, nsmul_eq_mul,
      Nat.cast_pow]
  rw [hchange, Fintype.sum_prod_type, Finset.sum_congr rfl (fun r _ => hinner r),
    ← Finset.mul_sum, hS, mul_zero]

/-- **不可约三次的 `degreeLT` 结式和为零**（`K = F_{q³}` 实例化）。 -/
theorem sum_degreeLT_resultant_cubic_eq_zero_of_irreducible {p : ℕ} [Fact p.Prime]
    [CharP k p] {D : k[X]} (hD : D.Monic) (hirr : Irreducible D)
    (hdeg : D.natDegree = 3) (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1) :
    (∑ r : Polynomial.degreeLT k 3,
        kummerChar φ (Polynomial.resultant D r.1)) = 0 := by
  classical
  haveI : Fintype (FiniteField.Extension k p 3) := Fintype.ofFinite _
  haveI : DecidableEq (FiniteField.Extension k p 3) := Classical.decEq _
  have hcard : Fintype.card (FiniteField.Extension k p 3) = Fintype.card k ^ 3 := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  obtain ⟨a, b, c, -, -, -, hfac⟩ :=
    exists_roots_cubic (k := k) (K := FiniteField.Extension k p 3) hcard hD hirr hdeg
  have ha : Polynomial.aeval a D = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hfac]
    simp
  exact sum_degreeLT_resultant_cubic_eq_zero (K := FiniteField.Extension k p 3)
    hD hirr hdeg hcard a ha φ hφ1

end Kummer
end FormalDerivativeRiemann
