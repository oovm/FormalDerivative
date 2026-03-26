import FormalDerivativeSchanuel.Positive.KubotaTwist
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Kubota–Pellarin 扭转引理（下降层：`p` 次根机器）

本文件为 Pellarin（2007）短证明中下降算法的算术层：在特征 `p` 的完美域上，
Frobenius 展开 `expand p` 与 `p` 次幂、偏导数、扭转特征向量之间的关系。

交付：
* `expand_map_frobenius`：`expand p (P.map frob) = P ^ p`（特征 `p` 的 freshman's dream）；
* `exists_expand_of_dvd`：若 `P` 的全部指数被 `p` 整除，则 `P` 是 `expand p` 的像；
* `pderiv_pow_charP`：`p` 次幂的偏导数为零；
* `isEigenWith_pthRoot`：若 `F ^ p` 是扭转特征向量，则 `F` 也是（特征值取 `p` 次根）。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Kubota

open MvPolynomial

variable {U : Type*} [Field U]
variable {ι : Type*}

/-- 特征 `p` 下，`p` 次幂的偏导数为零。 -/
theorem pderiv_pow_charP {p : ℕ} [CharP U p] (F : MvPolynomial ι U) (i : ι) :
    MvPolynomial.pderiv i (F ^ p) = 0 := by
  rw [MvPolynomial.pderiv_pow]
  have hp : ((p : ℕ) : MvPolynomial ι U) = 0 :=
    (CharP.cast_eq_zero_iff _ p p).mpr dvd_rfl
  rw [hp, zero_mul, zero_mul]

/-- **Frobenius 展开**：`expand p (P.map frob) = P ^ p`。 -/
theorem expand_map_frobenius {p : ℕ} [CharP U p] [Fact p.Prime]
    (P : MvPolynomial ι U) :
    MvPolynomial.expand p (P.map (frobenius U p)) = P ^ p := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [map_C, MvPolynomial.expand_C, frobenius_def, MvPolynomial.C_pow]
  | add q r hq hr => rw [map_add, map_add, hq, hr, add_pow_char]
  | mul_X q i hq =>
      rw [map_mul, map_X, map_mul, hq, mul_pow]
      simp

/-- **指数可除性 ⇒ `expand` 原像**：若 `P` 的每个指数都被 `p` 整除，则
`P = expand p Q`。构造为逐项把指数除以 `p`。 -/
theorem exists_expand_of_dvd (p : ℕ) (P : MvPolynomial ι U)
    (h : ∀ m ∈ P.support, ∀ i, p ∣ m i) :
    ∃ Q, MvPolynomial.expand p Q = P := by
  classical
  refine ⟨∑ m ∈ P.support,
    MvPolynomial.monomial (m.mapRange (fun n => n / p) (Nat.zero_div p)) (P.coeff m), ?_⟩
  rw [map_sum]
  calc ∑ m ∈ P.support, MvPolynomial.expand p
        (MvPolynomial.monomial (m.mapRange (fun n => n / p) (Nat.zero_div p))
          (P.coeff m))
      = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [MvPolynomial.expand_monomial]
        have hmiss : p • (m.mapRange (fun n => n / p) (Nat.zero_div p)) = m := by
          ext j
          simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
          exact Nat.mul_div_cancel' (h m hm j)
        rw [hmiss]
    _ = P := (MvPolynomial.as_sum P).symm

/-- **`p` 次根的扭转传播**：若 `F ^ p` 是特征向量（特征值 `c`），
则 `F` 是特征向量，特征值为 `c` 的 `p` 次根 `(frobeniusEquiv U p).symm c`。 -/
theorem isEigenWith_pthRoot {p : ℕ} [CharP U p] [PerfectField U] [Fact p.Prime]
    {σ : U ≃+* U} {A B : ι → U} {c : U} {F : MvPolynomial ι U}
    (h : IsEigenWith σ A B c (F ^ p)) :
    IsEigenWith σ A B ((frobeniusEquiv U p).symm c) F := by
  unfold IsEigenWith at *
  rw [twist_pow] at h
  have hc : ((frobeniusEquiv U p).symm c) ^ p = c := by
    have h1 := frobenius_apply_frobeniusEquiv_symm U p c
    rwa [frobenius_def] at h1
  have hC : (MvPolynomial.C c : MvPolynomial ι U)
      = (MvPolynomial.C ((frobeniusEquiv U p).symm c) : MvPolynomial ι U) ^ p := by
    rw [← MvPolynomial.C_pow, hc]
  refine frobenius_inj (MvPolynomial ι U) p ?_
  rw [frobenius_def, frobenius_def, mul_pow, ← hC]
  simpa only [← twist_pow] using h

/-- **指数可除性**：若 `P` 的所有偏导数消失，则其支撑中的指数各坐标被 `p` 整除。 -/
theorem dvd_of_pderiv_eq_zero {p : ℕ} [CharP U p] {P : MvPolynomial ι U}
    (h : ∀ i, MvPolynomial.pderiv i P = 0) {m : ι →₀ ℕ} (hm : m ∈ P.support) (i : ι) :
    p ∣ m i := by
  classical
  by_contra hpi
  have hmi : m i ≠ 0 := fun h0 => hpi (h0 ▸ dvd_zero p)
  have h1 := MvPolynomial.coeff_pderiv (i := i) P (m - Finsupp.single i 1)
  rw [h i] at h1
  simp only [AddMonoidAlgebra.coeff_zero] at h1
  have hadd : (m - Finsupp.single i 1) + Finsupp.single i 1 = m := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [Nat.sub_one_add_one hmi]
    · simp [Finsupp.single_eq_of_ne hj]
  have hsub : ((((m - Finsupp.single i 1 : ι →₀ ℕ) i : ℕ)) : U) + 1 = ((m i : ℕ) : U) := by
    have h2 : (m - Finsupp.single i 1 : ι →₀ ℕ) i = m i - 1 := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    rw [h2, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hmi), Nat.cast_one]
    ring
  rw [hadd, hsub] at h1
  have hc : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hzero : ((m i : ℕ) : U) = 0 := by
    rcases mul_eq_zero.mp h1.symm with h2 | h2
    · exact absurd h2 hc
    · exact h2
  exact hpi ((CharP.cast_eq_zero_iff U p (m i)).mp hzero)

/-- **指数可除 ⇒ `p` 次幂**（完美域上）：若 `P` 的每个指数各坐标都被 `p` 整除，
则 `P` 是 `p` 次幂。 -/
theorem exists_eq_pow_of_dvd_coeff {p : ℕ} [CharP U p] [PerfectField U] [Fact p.Prime]
    {P : MvPolynomial ι U} (h : ∀ m ∈ P.support, ∀ i, p ∣ m i) :
    ∃ F, P = F ^ p := by
  classical
  refine ⟨∑ m ∈ P.support,
    MvPolynomial.monomial (m.mapRange (fun n => n / p) (Nat.zero_div p))
      ((frobeniusEquiv U p).symm (P.coeff m)), ?_⟩
  rw [sum_pow_char]
  calc P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) :=
        MvPolynomial.as_sum P
    _ = ∑ m ∈ P.support, (MvPolynomial.monomial
          (m.mapRange (fun n => n / p) (Nat.zero_div p))
          ((frobeniusEquiv U p).symm (P.coeff m))) ^ p := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [MvPolynomial.monomial_pow]
        have hmiss : p • (m.mapRange (fun n => n / p) (Nat.zero_div p)) = m := by
          ext j
          simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
          exact Nat.mul_div_cancel' (h m hm j)
        have hroot : ((frobeniusEquiv U p).symm (P.coeff m)) ^ p = P.coeff m := by
          have h1 := frobenius_apply_frobeniusEquiv_symm U p (P.coeff m)
          rwa [frobenius_def] at h1
        rw [hmiss, hroot]

/-- **全偏导为零 ⇒ `p` 次幂**（完美域上）。 -/
theorem exists_eq_pow_of_forall_pderiv_eq_zero {p : ℕ} [CharP U p] [PerfectField U]
    [Fact p.Prime] {P : MvPolynomial ι U} (h : ∀ i, MvPolynomial.pderiv i P = 0) :
    ∃ F, P = F ^ p :=
  exists_eq_pow_of_dvd_coeff fun m hm i => dvd_of_pderiv_eq_zero h hm i

end Kubota
end FormalDerivativeSchanuel
