import FormalDerivativeFermat.Counterexamples.OtherFields
import FormalDerivativeFermat.Problem.Statements

/-!
# 统一反例接口

把已有的根扩张、满射幂映射与 Frobenius 反例包装成统一的
`FermatSolvable n K`，供后续实验共用。
-/

namespace FormalDerivative

/-- 根扩张见证：域含非零的 `2` 的 `n` 次根时，费马方程可解。 -/
theorem fermatSolvable_of_two_pow {K : Type*} [Field K] {n : ℕ} {z : K}
    (hz0 : z ≠ 0) (hz : z ^ n = 2) : FermatSolvable n K := by
  obtain ⟨x, y, z, hx, hy, hz', h⟩ := fermat_solvable_of_two_pow hz0 hz
  unfold FermatSolvable FermatTriple
  exact ⟨x, y, z, hx, hy, hz', h⟩

/-- 满射幂映射见证：存在 `x^n ≠ z^n` 时，费马方程可解。 -/
theorem fermatSolvable_of_surjective_pow {K : Type*} [Field K] {n : ℕ} (hn : n ≠ 0)
    (hsurj : Function.Surjective fun x : K => x ^ n)
    (hnt : ∃ x z : K, x ≠ 0 ∧ z ≠ 0 ∧ x ^ n ≠ z ^ n) : FermatSolvable n K := by
  obtain ⟨x, y, z, hx, hy, hz, h⟩ :=
    exists_fermat_solution_of_surjective_pow hn hsurj hnt
  unfold FermatSolvable FermatTriple
  exact ⟨x, y, z, hx, hy, hz, h⟩

/-- Frobenius 见证：奇特征 `p` 的域上费马方程可解。 -/
theorem fermatSolvable_char_p {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (hp : p ≠ 2) : FermatSolvable p K := by
  obtain ⟨x, y, z, hx, hy, hz, h⟩ := fermat_solvable_char_p (K := K) p hp
  unfold FermatSolvable FermatTriple
  exact ⟨x, y, z, hx, hy, hz, h⟩

end FormalDerivative
