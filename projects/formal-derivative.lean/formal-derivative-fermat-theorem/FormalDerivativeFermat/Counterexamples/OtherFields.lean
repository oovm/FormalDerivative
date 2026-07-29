import FormalDerivativeFermat.Counterexamples.CharPCounterexample
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# 其他域上的费马反例

本文件把具体反例提升为一般判据：

* `fermat_solvable_of_two_pow`：域中含非零的 `2` 的 `n` 次根时，
  `1^n + 1^n = z^n` 直接给出非平凡解。它覆盖 `ℚ(2^{1/n})`、`ℝ`、`ℂ`
  以及 `2` 恰好是 `n` 次幂的有限域。
* `fermat_solvable_of_surjective_pow`：若 `n` 次幂映射满射，且存在两个
  非零元素的 `n` 次幂不相等，则可解出 `y`。
* `fermat_solvable_char_p`：特征 `p`（`p` 为奇素数）的域上，
  Frobenius 给出 `1^p + 1^p = 2^p` 的非平凡解。
* `complex_fermat_solvable` 与 `real_fermat_solvable` 是前两条的特化。

这些结论说明：费马方程失败与否取决于 `n` 次幂映射与加法关系的互动，
而不是域公理本身。
-/

namespace FormalDerivative

/-- 若域中含非零的 `2` 的 `n` 次根，则费马方程有非平凡解。 -/
theorem fermat_solvable_of_two_pow {K : Type*} [Field K] {n : ℕ} {z : K}
    (hz0 : z ≠ 0) (hz : z ^ n = 2) :
    ∃ x y z : K, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n := by
  refine ⟨1, 1, z, one_ne_zero, one_ne_zero, hz0, ?_⟩
  simpa [one_add_one_eq_two] using hz.symm

/-- 若 `n` 次幂映射满射，且存在 `x^n ≠ z^n`，则可解出非零的 `y`。 -/
theorem fermat_solvable_of_surjective_pow {K : Type*} [Field K] {n : ℕ} (hn : n ≠ 0)
    (hsurj : Function.Surjective fun x : K => x ^ n)
    {x z : K} (hxz : x ^ n ≠ z ^ n) :
    ∃ y : K, y ≠ 0 ∧ x ^ n + y ^ n = z ^ n := by
  obtain ⟨y, hy⟩ := hsurj (z ^ n - x ^ n)
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hxz
    have h : z ^ n - x ^ n = 0 := by simpa [hn] using hy.symm
    exact (sub_eq_zero.mp h).symm
  refine ⟨y, hy0, ?_⟩
  have hy' : y ^ n = z ^ n - x ^ n := hy
  rw [hy']
  ring

/-- 满射幂映射版本的存在形式。 -/
theorem exists_fermat_solution_of_surjective_pow {K : Type*} [Field K] {n : ℕ}
    (hn : n ≠ 0) (hsurj : Function.Surjective fun x : K => x ^ n)
    (hnt : ∃ x z : K, x ≠ 0 ∧ z ≠ 0 ∧ x ^ n ≠ z ^ n) :
    ∃ x y z : K, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n := by
  obtain ⟨x, z, hx, hz, hxz⟩ := hnt
  obtain ⟨y, hy0, hxy⟩ := fermat_solvable_of_surjective_pow hn hsurj hxz
  exact ⟨x, y, z, hx, hy0, hz, hxy⟩

/-- 特征 `p`（`p` 为奇素数）的域上，Frobenius 给出非平凡解。 -/
theorem fermat_solvable_char_p {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (hp : p ≠ 2) :
    ∃ x y z : K, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ p + y ^ p = z ^ p := by
  refine ⟨1, 1, 2, one_ne_zero, one_ne_zero,
    CharP.cast_ne_zero_of_ne_of_prime (R := K) Nat.prime_two hp, ?_⟩
  simpa [one_add_one_eq_two] using
    (add_pow_char (R := K) (x := (1 : K)) (y := (1 : K)) (p := p)).symm

/-- 复数域上，`2` 有任意 `n` 次根，因此费马方程有非平凡解。 -/
theorem complex_fermat_solvable {n : ℕ} (hn : n ≠ 0) :
    ∃ x y z : ℂ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (Nat.pos_of_ne_zero hn)
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp [hn] at hz
  exact fermat_solvable_of_two_pow hz0 hz

/-- 实数域上，`2` 有任意正 `n` 次根，因此费马方程有非平凡解。 -/
theorem real_fermat_solvable {n : ℕ} (hn : n ≠ 0) :
    ∃ x y z : ℝ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n := by
  let z : ℝ := (2 : ℝ) ^ ((n : ℝ)⁻¹)
  have hz : z ^ n = 2 := by
    have h := Real.rpow_inv_natCast_pow (x := (2 : ℝ)) (n := n) (by norm_num) hn
    simpa [z] using h
  have hz0 : z ≠ 0 := by
    intro h
    simp [h, hn] at hz
  exact fermat_solvable_of_two_pow hz0 hz

end FormalDerivative
