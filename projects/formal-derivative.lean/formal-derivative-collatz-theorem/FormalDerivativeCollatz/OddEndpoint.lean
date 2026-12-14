import FormalDerivativeCollatz.Families

/-!
# 从奇数终点判定整段分支

对正指数词，仿射分子恰好除出奇数足以恢复全部中间整除及奇性。
这使两份不同词在同一个真实输入上的末端比较具有严格的非零性。
-/

namespace FormalDerivativeCollatz

private theorem odd_output {w : List ℕ} {n : ℕ}
    (hn : Odd n) (hw : Realizes w n) : Odd (iterate w n) := by
  induction w generalizing n with
  | nil => exact hn
  | cons a w ih =>
    obtain ⟨_, ho, ht⟩ := (realizes_cons a w n).mp hw
    exact ih ho ht

/-- 对正指数词，仿射终点为奇整数当且仅当输入为奇数且逐步实现该词。 -/
theorem odd_affine_endpoint_iff {w : List ℕ} {n : ℕ} (hp : ∀ a ∈ w, 0 < a) :
    (∃ m : ℕ, Odd m ∧ affineNum w n = 2 ^ w.sum * m) ↔ Odd n ∧ Realizes w n := by
  constructor
  · rintro ⟨m, hm, he⟩
    by_cases hnil : w = []
    · subst w
      simp [affineNum] at he
      exact ⟨he.symm ▸ hm, trivial⟩
    obtain ⟨c, _, hc, hr⟩ := realizes_class hnil hp
    have hreal := (hr c).mpr (Nat.ModEq.refl c)
    have ho := odd_output hc hreal
    have hmod : m ≡ iterate w c [MOD 2] := by
      rw [Nat.ModEq, Nat.odd_iff.mp hm, Nat.odd_iff.mp ho]
    have hboth : affineNum w n ≡ affineNum w c [MOD 2 ^ (w.sum + 1)] := by
      rw [he, pow_succ, show affineNum w c = 2 ^ w.sum * iterate w c from
        (iterate_mul_pow_sum w c hreal).symm]
      exact hmod.mul_left' (2 ^ w.sum)
    have hcop := (coprime_two_pow_three (w.sum + 1)).symm.pow_left w.length
    have heq := modEq_of_mul_left_cancel hcop
      (Nat.ModEq.add_right_cancel' (weight w) hboth)
    have hd : 2 ∣ 2 ^ (w.sum + 1) := by
      rw [pow_succ]
      exact dvd_mul_left _ _
    exact ⟨odd_of_modEq_odd hd hc heq, (hr n).mpr heq⟩
  · rintro ⟨hn, hw⟩
    exact ⟨iterate w n, odd_output hn hw, (iterate_mul_pow_sum w n hw).symm⟩

/-- 若第一份词给出奇整数终点，另一份不同的等长词在同一输入处与它严格错开。
结论用交叉乘法表示，不要求第二份词可实现。 -/
theorem affine_cross_ne_of_odd_endpoint {w v : List ℕ} {n m : ℕ}
    (hw : ∀ a ∈ w, 0 < a) (hv : ∀ a ∈ v, 0 < a)
    (hlen : w.length = v.length) (hne : w ≠ v)
    (hm : Odd m) (he : affineNum w n = 2 ^ w.sum * m) :
    2 ^ v.sum * affineNum w n ≠ 2 ^ w.sum * affineNum v n := by
  intro h
  rw [he, mul_left_comm] at h
  have he' := (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos w.sum) h).symm
  obtain ⟨hn, hr⟩ := (odd_affine_endpoint_iff hw).mp ⟨m, hm, he⟩
  have hr' := ((odd_affine_endpoint_iff hv).mp ⟨m, hm, he'⟩).2
  exact hne (realizes_word_unique_of_odd w v n hn hr hr' hlen)

end FormalDerivativeCollatz
