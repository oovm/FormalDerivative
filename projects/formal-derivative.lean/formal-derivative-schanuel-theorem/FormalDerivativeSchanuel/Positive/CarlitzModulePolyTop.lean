import FormalDerivativeSchanuel.Positive.CarlitzModuleTop

/-!
# `C_A(u)` 的顶项（25 号 · 第 3 步·二元实例，q = 2）

把 `iterEval` 的顶项结论累加到一般多项式：

`A ∈ F₂[θ]`、`A ≠ 0`、`d = deg A` ⇒ **`C_A(u)` 的顶项为 `u^{2^d}`**。

证明：把 `C_A(u)` 写成 `Σ_{n∈supp A} C_{θ^n}(u)`（系数非零即 `1`），
最高次 `d` 的项贡献顶项 `u^{2^d}`，其余 `n < d` 的项顶项 `≤ 2^d − 1`。

这说明 `θ^{2^d}·C_A(u)` 在 `u` 展开中最高项为 `u^0` 且系数 `1`——
即 `C_A(1/θ)` 在 `θ = 0` 处的极点阶恰为 `2^d`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Polynomial

/-- **求值展开**：`C_A(x) = Σ_{n∈supp A} a_n·C_{θ^n}(x)`。 -/
theorem eval_carlitzPoly (A : Polynomial (ZMod 2)) (x : KInf) :
    (carlitzPoly A).eval x
      = A.sum (fun n a => algebraMap (ZMod 2) KInf a
          * (carlitzThetaIter n).eval x) := by
  classical
  induction A using Polynomial.induction_on' with
  | add A B hA hB =>
      rw [carlitzPoly_add, Polynomial.eval_add, hA, hB]
      exact (Polynomial.sum_add_index A B
        (fun n a => algebraMap (ZMod 2) KInf a * (carlitzThetaIter n).eval x)
        (fun n => by simp) (fun n a b => by simp [map_add, add_mul])).symm
  | monomial n a =>
      rw [carlitzPoly_monomial]
      rw [Polynomial.sum_monomial_index _ _ (by simp)]
      simp [Polynomial.eval_mul]

/-- **有限和的支撑上界**。 -/
theorem hasSupportLe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → KInf) (M : ℤ)
    (h : ∀ i ∈ s, HasSupportLe (f i) M) :
    HasSupportLe (∑ i ∈ s, f i) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSupportLe_zero M
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))) le_rfl

/-- **`C_A(u)` 的顶项**：`u^{2^{deg A}}`（`A ≠ 0`）。 -/
theorem hasTopTerm_eval_carlitzPoly (A : Polynomial (ZMod 2)) (hA : A ≠ 0) :
    HasTopTerm ((carlitzPoly A).eval uInf) (((2 ^ A.natDegree : ℕ) : ℤ)) := by
  classical
  set d : ℕ := A.natDegree with hd
  rw [eval_carlitzPoly, Polynomial.sum_def]
  -- 支撑上的系数非零即 1，求和项化为 `iterEval n`
  have hterm : ∀ n ∈ A.support,
      algebraMap (ZMod 2) KInf (A.coeff n) * (carlitzThetaIter n).eval uInf
        = iterEval n := by
    intro n hn
    have hne : A.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    rcases zmod_two_eq_zero_or_one (A.coeff n) with h0 | h1
    · exact absurd h0 hne
    · rw [h1, map_one, one_mul]
      rfl
  rw [Finset.sum_congr rfl hterm]
  have hdmem : d ∈ A.support := by
    rw [Polynomial.mem_support_iff, hd, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hA
  have hsplit : (∑ n ∈ A.support, iterEval n)
      = iterEval d + ∑ n ∈ A.support.erase d, iterEval n := by
    rw [← Finset.sum_erase_add _ _ hdmem]
    ring
  rw [hsplit]
  -- 其余项的支撑上界 `2^d − 1`
  have hrest : HasSupportLe (∑ n ∈ A.support.erase d, iterEval n)
      (((2 ^ d : ℕ) : ℤ) - 1) := by
    apply hasSupportLe_finset_sum
    intro n hn
    rw [Finset.mem_erase] at hn
    obtain ⟨hnd, hnsupp⟩ := hn
    have hnle : n ≤ d := Polynomial.le_natDegree_of_mem_supp n hnsupp
    have hnlt : n < d := lt_of_le_of_ne hnle hnd
    have hpow : (2 : ℕ) ^ n < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) hnlt
    have hle : (((2 ^ n : ℕ) : ℤ)) ≤ (((2 ^ d : ℕ) : ℤ)) - 1 := by
      have h2 : ((2 ^ n : ℕ) : ℤ) < ((2 ^ d : ℕ) : ℤ) := by exact_mod_cast hpow
      linarith
    exact (hasTopTerm_iterEval n).1.mono hle
  have htop : HasTopTerm (iterEval d) (((2 ^ d : ℕ) : ℤ)) := hasTopTerm_iterEval d
  exact htop.add hrest (by omega)

end Omega
end Positive
end FormalDerivativeSchanuel
