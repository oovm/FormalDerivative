import FormalDerivativeRiemann.KummerQuarticBaseChange
import FormalDerivativeRiemann.GeneralCubicBaseChange

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 混合 `(1,3)` 型四次的首项系数（逻辑块 S11）

`D = (X − c)·g`（`g` 首一不可约三次、`g(c) ≠ 0`）时 `‖A_3‖ = q^{3/2}`。

证明：`g` 在三次扩张 `K = F_{q³}` 上分裂（`exists_roots_cubic`），
四个根 `(c, a0, b0, c0)` 互异（`g(c) ≠ 0` 排除 `c`，`g` 可分保证其余互异），
于是由 S7c-2 的基变换下降 `norm_AQ_three_of_base_change_quartic` 得结论。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- **混合 `(1,3)` 型四次的首项系数**：`‖A_3‖ = q^{3/2}`。 -/
theorem norm_AQ_three_quartic_linear_cubic (p : ℕ) [Fact p.Prime] [CharP k p]
    {D g : k[X]} {c : k} (hD : D = (Polynomial.X - Polynomial.C c) * g)
    (hg : g.Monic) (hgirr : Irreducible g) (hgdeg : g.natDegree = 3)
    (hc : g.eval c ≠ 0)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) (hφ3 : φ.1 ^ 3 = 1) :
    ‖AQ (kummerRes φ.1 D) 3‖ = (Real.sqrt (Fintype.card k)) ^ 3 := by
  classical
  -- 次数与首一
  have hXc : (Polynomial.X - Polynomial.C c : k[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero c
  have hg0 : g ≠ 0 := hg.ne_zero
  have hDmonic : D.Monic := by
    rw [hD]
    exact (Polynomial.monic_X_sub_C c).mul hg
  have hdegD : D.natDegree = 4 := by
    rw [hD, Polynomial.natDegree_mul hXc hg0, Polynomial.natDegree_X_sub_C, hgdeg]
  -- 三次扩张
  let K := FiniteField.Extension k p 3
  haveI : NeZero (3 : ℕ) := ⟨by norm_num⟩
  have hcardK : Fintype.card K = Fintype.card k ^ 3 := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := k) p 3,
      ← Nat.card_eq_fintype_card]
  obtain ⟨a0, b0, c0, hab, hac, hbc, hfac⟩ :=
    exists_roots_cubic (K := K) hcardK hg hgirr hgdeg
  -- 四个根
  let a : Fin 4 → K := Fin.cases (algebraMap k K c) ![a0, b0, c0]
  -- `a0, b0, c0` 是 `g` 的根
  have ha0root : (g.map (algebraMap k K)).eval a0 = 0 := by
    rw [hfac]
    simp
  have hb0root : (g.map (algebraMap k K)).eval b0 = 0 := by
    rw [hfac]
    simp
  have hc0root : (g.map (algebraMap k K)).eval c0 = 0 := by
    rw [hfac]
    simp
  -- `algebraMap c` 不是根
  have hcK0 : algebraMap k K c ≠ a0 := by
    intro h
    apply hc
    have h1 : algebraMap k K (g.eval c) = 0 := by
      rw [← Polynomial.eval₂_at_apply (algebraMap k K) c,
        ← Polynomial.eval_map (algebraMap k K) (algebraMap k K c), h, ha0root]
    exact (algebraMap k K).injective (by simpa using h1)
  have hcK1 : algebraMap k K c ≠ b0 := by
    intro h
    apply hc
    have h1 : algebraMap k K (g.eval c) = 0 := by
      rw [← Polynomial.eval₂_at_apply (algebraMap k K) c,
        ← Polynomial.eval_map (algebraMap k K) (algebraMap k K c), h, hb0root]
    exact (algebraMap k K).injective (by simpa using h1)
  have hcK2 : algebraMap k K c ≠ c0 := by
    intro h
    apply hc
    have h1 : algebraMap k K (g.eval c) = 0 := by
      rw [← Polynomial.eval₂_at_apply (algebraMap k K) c,
        ← Polynomial.eval_map (algebraMap k K) (algebraMap k K c), h, hc0root]
    exact (algebraMap k K).injective (by simpa using h1)
  -- 互异
  have ha_inj : Function.Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hcK0
    · exact absurd hij hcK1
    · exact absurd hij hcK2
    · exact absurd hij.symm hcK0
    · rfl
    · exact absurd hij hab
    · exact absurd hij hac
    · exact absurd hij.symm hcK1
    · exact absurd hij.symm hab
    · rfl
    · exact absurd hij hbc
    · exact absurd hij.symm hcK2
    · exact absurd hij.symm hac
    · exact absurd hij.symm hbc
    · rfl
  -- 分裂证书
  have hDmap : D.map (algebraMap k K) = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (a i)) := by
    rw [hD, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hfac]
    rw [Fin.prod_univ_succ]
    have h0 : a 0 = algebraMap k K c := rfl
    have h1 : a (Fin.succ 0) = a0 := rfl
    have h2 : a (Fin.succ 1) = b0 := rfl
    have h3 : a (Fin.succ 2) = c0 := rfl
    rw [h0, Fin.prod_univ_three, h1, h2, h3]
  -- 基变换下降
  exact norm_AQ_three_of_base_change_quartic (k := k) K (N := 3) hcardK
    hDmonic hdegD hφ1 hφ3 ha_inj hDmap

end Kummer
end FormalDerivativeRiemann
