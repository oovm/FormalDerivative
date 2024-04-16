import FormalDerivative.Instances.ArithmeticDerivative

/-!
# 具体配平权重见证：`1 + 8 = 9`

取权重只在素数 `2`、`3` 上非零，`w(2) = 1`，`w(3) = 2`。则

* `D(8) = 3 · 2^2 · 1 = 12`；
* `D(9) = 2 · 3^1 · 2 = 12`；
* 因此 `D(9) = D(1) + D(8)`，一阶配平成立；
* `W(1, 8) = 1 · D(8) - 8 · D(1) = 12 ≠ 0`。

该见证同时满足一般条件性 abc 界，因此可作为“给定三元组后选择权重”路线的
具体验收样例。它不主张权重对整族三元组统一存在或足够小。
-/

namespace FormalDerivative

/-- 具体配平权重：只在素数 `2`、`3` 上非零，取值 `1`、`2`。 -/
def witnessWeight : ℕ → ℤ := fun p => if p = 2 then 1 else if p = 3 then 2 else 0

theorem witnessWeight_two : witnessWeight 2 = 1 := by
  simp [witnessWeight]

theorem witnessWeight_three : witnessWeight 3 = 2 := by
  simp [witnessWeight]

/-- `D(8) = 12`。 -/
theorem witness_derivative_eight :
    weightedArithmeticDerivative witnessWeight (⟨8, by norm_num⟩ : NatPos) = 12 := by
  have h := weightedArithmeticDerivative_prime_pow witnessWeight (p := 2) (k := 3)
    Nat.prime_two (by norm_num : 0 < 3)
  norm_num [witnessWeight_two] at h ⊢
  exact h

/-- `D(9) = 12`。 -/
theorem witness_derivative_nine :
    weightedArithmeticDerivative witnessWeight (⟨9, by norm_num⟩ : NatPos) = 12 := by
  have h := weightedArithmeticDerivative_prime_pow witnessWeight (p := 3) (k := 2)
    Nat.prime_three (by norm_num : 0 < 2)
  norm_num [witnessWeight_three] at h ⊢
  exact h

/-- `1 + 8 = 9` 在该权重下一阶配平。 -/
theorem witness_balanced :
    weightedArithmeticDerivative witnessWeight (⟨9, by norm_num⟩ : NatPos) =
      weightedArithmeticDerivative witnessWeight (⟨1, by norm_num⟩ : NatPos) +
        weightedArithmeticDerivative witnessWeight (⟨8, by norm_num⟩ : NatPos) := by
  have h1 : weightedArithmeticDerivative witnessWeight (⟨1, by norm_num⟩ : NatPos) = 0 := by
    simp [show (⟨1, by norm_num⟩ : NatPos) = 1 from Subtype.ext rfl]
  rw [witness_derivative_nine, witness_derivative_eight, h1]
  norm_num

/-- 该见证的 Wronskian 非零：`W(1, 8) = 12`。 -/
theorem witness_wronskian :
    (1 : ℤ) * weightedArithmeticDerivative witnessWeight (⟨8, by norm_num⟩ : NatPos) -
        (8 : ℤ) * weightedArithmeticDerivative witnessWeight (⟨1, by norm_num⟩ : NatPos) =
      12 := by
  have h1 : weightedArithmeticDerivative witnessWeight (⟨1, by norm_num⟩ : NatPos) = 0 := by
    simp [show (⟨1, by norm_num⟩ : NatPos) = 1 from Subtype.ext rfl]
  rw [witness_derivative_eight, h1]
  norm_num

open UniqueFactorizationMonoid in
/-- 具体见证同时满足一般条件性 abc 界。 -/
theorem witness_abc_bound :
    (9 : ℕ) ≤ radical (1 * 8 * 9) *
      (weightedLogSize witnessWeight 1 + weightedLogSize witnessWeight 8) :=
  abc_le_radical_mul_weightedLogSize (w := witnessWeight)
    (a := ⟨1, by norm_num⟩) (b := ⟨8, by norm_num⟩) (c := ⟨9, by norm_num⟩)
    (by decide) (by decide) rfl witness_balanced (by
      have h : (1 : ℤ) * weightedArithmeticDerivative witnessWeight
            (⟨8, by norm_num⟩ : NatPos) -
          (8 : ℤ) * weightedArithmeticDerivative witnessWeight
            (⟨1, by norm_num⟩ : NatPos) ≠ 0 := by
        rw [witness_wronskian]
        norm_num
      simpa using h)

end FormalDerivative
