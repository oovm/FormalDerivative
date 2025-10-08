import FormalDerivativeRiemann.DiagonalQuadChar

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 四次纤维计数：`#{x : x⁴ = y} = 1 + η(y)`（逻辑块 F2-e2a）

`−1` 非平方（即 `q ≡ 3 mod 4`）时没有 4 阶特征，但 `x⁴` 的纤维仍可显式算出：

* `y = 0`：唯一解 `x = 0`；
* `y ≠ 0` 非平方：无解（`x⁴ = (x²)²` 总是平方）；
* `y ≠ 0` 平方，`y = r²`：`x⁴ = y ⟺ x² = r ∨ x² = −r`，两条各贡献
  `1 + η(±r)` 个解，而 `η(−r) = −η(r)` 使和恰为 `2 = 1 + η(y)`。

这正是 F2-e2b 把 `Σ_x χ(x⁴ − 1)` 化成 Jacobi 和所需的纤维半边。
-/

namespace FormalDerivativeRiemann
namespace Diagonal

open Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `(2 : F) ≠ 0` 时 `ringChar F ≠ 2`。 -/
theorem ringChar_ne_two_of_two_ne_zero (h2 : (2 : F) ≠ 0) : ringChar F ≠ 2 := by
  intro hc
  apply h2
  have h := ringChar.Nat.cast_ringChar (R := F)
  rw [hc] at h
  simpa using h

/-- `Nat.card` 与 `Finset.filter` 计数一致。 -/
theorem natCard_eq_filter_card (p : F → Prop) [DecidablePred p] :
    Nat.card {x : F | p x} = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr ⟨fun x => ⟨x, by
      simpa only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] using x.property⟩,
    fun x => ⟨x, by
      simpa only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] using x.property⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- **四次纤维计数**：`#{x : x⁴ = y} = 1 + η(y)`（`q` 奇、`−1` 非平方）。 -/
theorem card_x4_eq (h2 : (2 : F) ≠ 0) (hneg : ¬ IsSquare (-1 : F)) (y : F) :
    (Nat.card {x : F | x ^ 4 = y} : ℂ) = 1 + quadCharC (F := F) y := by
  classical
  have hodd : Odd (Fintype.card F) :=
    Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two (ringChar_ne_two_of_two_ne_zero h2))
  have hbridge : ∀ c : F, ((Finset.univ.filter (fun x : F => x ^ 2 = c)).card : ℂ)
      = 1 + quadCharC (F := F) c := by
    intro c
    rw [← natCard_eq_filter_card]
    exact card_sq_eq hodd c
  rcases eq_or_ne y 0 with rfl | hy
  · have hset : Finset.univ.filter (fun x : F => x ^ 4 = (0 : F)) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => (pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).mp h,
        fun h => by rw [h]; norm_num⟩
    have hnat : Nat.card {x : F | x ^ 4 = (0 : F)} = 1 := by
      rw [natCard_eq_filter_card, hset, Finset.card_singleton]
    rw [hnat, Nat.cast_one]
    have h0 : quadCharC (F := F) 0 = 0 := by
      rw [quadCharC_apply, quadraticChar_zero]
      norm_num
    rw [h0, add_zero]
  · by_cases hsq : IsSquare y
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact hy (by rw [hr]; ring)
      have hy2 : y = r ^ 2 := by rw [pow_two]; exact hr
      have hset : Finset.univ.filter (fun x : F => x ^ 4 = y) =
          Finset.univ.filter (fun x : F => x ^ 2 = r) ∪
            Finset.univ.filter (fun x : F => x ^ 2 = -r) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hx
          have e1 : (x ^ 2) ^ 2 = x ^ 4 := by ring
          have hx' : (x ^ 2) ^ 2 = r ^ 2 := by
            rw [e1, hx]
            exact hy2
          have hfac : (x ^ 2 - r) * (x ^ 2 + r) = 0 := by
            have h : (x ^ 2) ^ 2 - r ^ 2 = (x ^ 2 - r) * (x ^ 2 + r) := by ring
            rw [← h, hx', sub_self]
          rcases mul_eq_zero.mp hfac with h | h
          · left
            exact sub_eq_zero.mp h
          · right
            linear_combination h
        · rintro (hx | hx)
          · have e1 : (x ^ 2) ^ 2 = x ^ 4 := by ring
            rw [← e1, hx]
            exact hy2.symm
          · have e1 : (x ^ 2) ^ 2 = x ^ 4 := by ring
            rw [← e1, hx]
            have hsq' : (-r) ^ 2 = r ^ 2 := by ring
            rw [hsq']
            exact hy2.symm
      have hdisj : Disjoint (Finset.univ.filter (fun x : F => x ^ 2 = r))
          (Finset.univ.filter (fun x : F => x ^ 2 = -r)) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
        have hneg_eq : r = -r := hx.symm.trans hx'
        have hsum : r + r = 0 := by
          nth_rewrite 1 [hneg_eq]
          exact neg_add_cancel r
        have h2r : (2 : F) * r = 0 := by
          rw [two_mul]
          exact hsum
        rcases mul_eq_zero.mp h2r with h | h
        · exact h2 h
        · exact hr0 h
      have hnat : Nat.card {x : F | x ^ 4 = y} =
          (Finset.univ.filter (fun x : F => x ^ 4 = y)).card := natCard_eq_filter_card _
      rw [hnat, hset, Finset.card_union_of_disjoint hdisj]
      push_cast
      rw [hbridge r, hbridge (-r)]
      have hηneg : quadCharC (F := F) (-r) = -quadCharC r := by
        rw [show (-r : F) = (-1) * r by ring, map_mul, quadCharC_neg_one hneg]
        ring
      have hy1 : quadCharC (F := F) y = 1 := by
        rw [hy2, quadCharC_apply, quadraticChar_sq_one' hr0]
        norm_num
      rw [hηneg, hy1]
      ring
    · have hempty : Finset.univ.filter (fun x : F => x ^ 4 = y) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem (fun x hx => ?_)
        rw [Finset.mem_filter] at hx
        exact hsq ⟨x ^ 2, by rw [← hx.2]; ring⟩
      have hnat : Nat.card {x : F | x ^ 4 = y} = 0 := by
        rw [natCard_eq_filter_card, hempty, Finset.card_empty]
      rw [hnat, Nat.cast_zero]
      have hq : quadraticChar F y = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
      rw [quadCharC_apply, hq]
      norm_num

end Diagonal
end FormalDerivativeRiemann
