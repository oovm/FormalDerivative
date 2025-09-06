import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Extension

/-!
# 一般有限域上的导子分层

18 号蓝图 §9 的分层 $P = P_D + U^p$ 与 §12.2 的 V2/V3 核对点依赖的代数事实，
在任意有限域 $K=\mathbb F_q$（$q = p^j$）上逐字成立：

* `frobenius_pth_surjective`：$x \mapsto x^p$ 在 $K$ 上满射（有限域完全）；
* `derivative_eq_zero_iff_pth`：$\ker(d/dT) = \{R^p\}$，且 $p$ 次根唯一；
* `exists_unique_of_derivative_eq`：同导数纤维 $P = P_0 + U^p$ 的双射参数化；
* `coeff_pth_eq_zero_of_not_dvd` / `coeff_add_pth_of_not_dvd`：$U^p$ 只动
  $p$ 的倍数位置的系数——窗口（首一性与次首项）在每个导数层上至多约束
  $U$ 的一个系数（§12.2 V2 的代数部分）；
* `squarefree_dvd_pth_sub`：$A$ 平方自由时 $A \mid U^p - V^p \leftrightarrow A \mid U - V$
  ——同余条件在层变量 $U$ 上是线性的（§12.2 V3 的代数部分）。

本模块只做代数。解析输入（Sawin–Shusterman 的估计）不在其中。
-/

namespace FormalDerivativeParity

open Polynomial

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [CharP K p] [Fact p.Prime]

/-- 有限域的 $p$ 次乘方映射满射：单射（整环二项式定理）加有限即满。 -/
theorem frobenius_pth_surjective : Function.Surjective (fun x : K => x ^ p) := by
  refine Finite.surjective_of_injective ?_
  intro x y h
  have hp0 : p ≠ 0 := Nat.Prime.ne_zero (Fact.out : p.Prime)
  rw [← sub_eq_zero]
  refine (pow_eq_zero_iff hp0).mp ?_
  have hb : x ^ p = y ^ p := h
  rw [sub_pow_char (R := K) (p := p) (x := x) (y := y), hb, sub_self]

/-- 系数逐点开 $p$ 次根：$\exists R,\ R^p = \operatorname{expand}_p Q$。 -/
theorem exists_pth_eq_expand (Q : K[X]) : ∃ R, R ^ p = expand K p Q := by
  classical
  have hpos : 0 < p := Nat.Prime.pos Fact.out
  have hsurj : Function.Surjective (fun x : K => x ^ p) := frobenius_pth_surjective
  let root (a : K) : K := Classical.choose (hsurj a)
  have hroot (a : K) : root a ^ p = a := Classical.choose_spec (hsurj a)
  let R := Q.support.sum fun i => monomial i (root (Q.coeff i))
  refine ⟨R, ?_⟩
  ext n
  have hRn : (R ^ p).coeff n = (if p ∣ n then R.coeff (n / p) else 0) ^ p := by
    rw [← map_frobenius_expand, coeff_map, coeff_expand hpos _ n, frobenius_def]
  rw [hRn, coeff_expand hpos _ n]
  split_ifs with hd
  · have hc : R.coeff (n / p)
      = if (n / p) ∈ Q.support then root (Q.coeff (n / p)) else 0 := by
      have hR : R = Q.support.sum fun i => monomial i (root (Q.coeff i)) := rfl
      rw [hR]
      simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', coeff_monomial_apply,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hc]
    split_ifs with hs
    · exact hroot _
    · have hq : Q.coeff (n / p) = 0 := by
        by_contra hne
        exact hs (mem_support_iff.mpr hne)
      rw [hq, zero_pow (Nat.ne_of_gt hpos)]
  · rw [zero_pow (Nat.ne_of_gt hpos)]

/-- 导数为零当且仅当是 $p$ 次幂。 -/
theorem derivative_eq_zero_iff_pth (P : K[X]) :
    P.derivative = 0 ↔ ∃ R, P = R ^ p := by
  constructor
  · intro hP
    obtain ⟨R, hR⟩ := exists_pth_eq_expand (contract p P)
    exact ⟨R, ((expand_contract p hP (Nat.Prime.ne_zero (Fact.out : p.Prime))).symm).trans hR.symm⟩
  · rintro ⟨R, rfl⟩
    rw [derivative_pow]
    simp only [show ((p : ℕ) : K) = 0 from CharP.cast_eq_zero K p, map_zero, zero_mul]

/-- $p$ 次根唯一：整环上 $(U-V)^p = 0$ 逼 $U = V$。 -/
theorem pth_injective : Function.Injective (fun R : K[X] => R ^ p) := by
  intro U V h
  have hp0 : p ≠ 0 := Nat.Prime.ne_zero (Fact.out : p.Prime)
  rw [← sub_eq_zero]
  refine (pow_eq_zero_iff hp0).mp ?_
  have hb : U ^ p = V ^ p := h
  rw [sub_pow_char (R := K[X]) (p := p) (x := U) (y := V), hb, sub_self]

/-- 同导数纤维的双射参数化：$P' = P_0'$ 当且仅当存在唯一 $U$ 使 $P = P_0 + U^p$。 -/
theorem exists_unique_of_derivative_eq (P P₀ : K[X]) (h : P.derivative = P₀.derivative) :
    ∃! U, P = P₀ + U ^ p := by
  obtain ⟨U, hU⟩ :=
    (derivative_eq_zero_iff_pth (P - P₀)).mp (by rw [derivative_sub, h, sub_self])
  refine ⟨U, ?_, ?_⟩
  · show P = P₀ + U ^ p
    rw [← hU]
    ring
  · intro V hV
    have hV' : P = P₀ + V ^ p := hV
    refine pth_injective ?_
    have : V ^ p = P - P₀ := by rw [hV']; ring
    show V ^ p = U ^ p
    rw [this, hU]

/-- $U^p$ 在不被 $p$ 整除的位置系数为零。 -/
theorem coeff_pth_eq_zero_of_not_dvd (U : K[X]) {n : ℕ} (hn : ¬ p ∣ n) :
    (U ^ p).coeff n = 0 := by
  have hpos : 0 < p := Nat.Prime.pos Fact.out
  rw [← map_frobenius_expand, coeff_map, coeff_expand hpos _ n, if_neg hn,
    frobenius_def, zero_pow (Nat.ne_of_gt hpos)]

/-- 窗口冻结：加 $U^p$ 不改变非 $p$ 倍数位置的系数（§12.2 V2 的代数部分）。 -/
theorem coeff_add_pth_of_not_dvd (P₀ U : K[X]) {n : ℕ} (hn : ¬ p ∣ n) :
    (P₀ + U ^ p).coeff n = P₀.coeff n := by
  rw [coeff_add, coeff_pth_eq_zero_of_not_dvd U hn, add_zero]

/-- $p$ 次幂的次数账。 -/
theorem natDegree_pth (U : K[X]) (hU : U ≠ 0) :
    (U ^ p).natDegree = p * U.natDegree := natDegree_pow U p

/-- 首一性等价：$R^p$ 首一当且仅当 $R$ 首一。 -/
theorem monic_pth_iff (R : K[X]) : (R ^ p).Monic ↔ R.Monic := by
  constructor
  · intro h
    rw [Monic, leadingCoeff_pow] at h
    show R.leadingCoeff = 1
    rw [← sub_eq_zero]
    refine (pow_eq_zero_iff (Nat.Prime.ne_zero (Fact.out : p.Prime))).mp ?_
    rw [sub_pow_char (R := K) (p := p), h, one_pow, sub_self]
  · intro h
    rw [Monic, leadingCoeff_pow, h, one_pow]

/-- 平方自由模数下 $p$ 次幂同余退化为线性同余（§12.2 V3 的代数部分）。 -/
theorem squarefree_dvd_pth_sub {A U V : K[X]} (hA : Squarefree A) :
    A ∣ U ^ p - V ^ p ↔ A ∣ U - V := by
  rw [← sub_pow_char (R := K[X]) (p := p) (x := U) (y := V)]
  exact Squarefree.dvd_pow_iff_dvd hA (Nat.Prime.ne_zero (Fact.out : p.Prime))

-- 公理审计
#print axioms frobenius_pth_surjective
#print axioms exists_pth_eq_expand
#print axioms derivative_eq_zero_iff_pth
#print axioms pth_injective
#print axioms exists_unique_of_derivative_eq
#print axioms coeff_pth_eq_zero_of_not_dvd
#print axioms coeff_add_pth_of_not_dvd
#print axioms natDegree_pth
#print axioms monic_pth_iff
#print axioms squarefree_dvd_pth_sub

end FormalDerivativeParity
