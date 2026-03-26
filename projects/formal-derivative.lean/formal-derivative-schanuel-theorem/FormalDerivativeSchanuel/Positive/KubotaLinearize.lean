import FormalDerivativeSchanuel.Positive.KubotaDescent
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Kubota–Pellarin 扭转引理（第三层：线性化下降）

Pellarin（2007）命题 1.1 的核心：非平凡扭转特征多项式经「偏导数 + `p` 次根」下降，
必产生形如 `∑ c_i X_i + B^p` 的特征多项式（`c_i ∈ U`，`B ∈ R`，某 `c_i ≠ 0`）。

机制是强归纳于总次数：
* 若所有 `∂_i P` 都是常数，则写 `P = ∑ c_i X_i + B^p`（因为非 `p` 可除指数的单项式
  被偏导数条件强制为零）；
* 否则某个 `∂_i P` 非恒定，它仍为特征向量且总次数严格下降；
* 若 `P = F^p` 情形由 `p` 次根下降处理。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Kubota

open MvPolynomial

variable {U : Type*} [Field U]
variable {ι : Type*}

/-! ## Finsupp 单点算术 -/

/-- `m ≠ 0` 于 `i` 处时，`(m − e_i) + e_i = m`。 -/
theorem add_tsub_single (m : ι →₀ ℕ) (i : ι) (hmi : m i ≠ 0) :
    (m - Finsupp.single i 1) + Finsupp.single i 1 = m := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [Nat.sub_one_add_one hmi]
  · simp [Finsupp.single_eq_of_ne hj]

/-- 同上，在系数环中的形式：`↑((m − e_i) i) + 1 = ↑(m i)`。 -/
theorem tsub_single_apply_add_one (m : ι →₀ ℕ) (i : ι) (hmi : m i ≠ 0) :
    ((((m - Finsupp.single i 1 : ι →₀ ℕ) i : ℕ)) : U) + 1 = ((m i : ℕ) : U) := by
  have h2 : (m - Finsupp.single i 1 : ι →₀ ℕ) i = m i - 1 := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
  rw [h2, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hmi), Nat.cast_one]
  ring

/-! ## 次数严格下降 -/

/-- 多项式 `p` 次幂的总次数（非零底数、整环上）。 -/
theorem totalDegree_pow_eq {n : ℕ} (B : MvPolynomial ι U) (hB : B ≠ 0) :
    (B ^ n).totalDegree = n * B.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero n hB) hB, ih]
      ring

/-- `m` 的指数和与 `m − e_i` 的指数和（`m i ≠ 0`）。 -/
theorem sum_tsub_single_add_one (m : ι →₀ ℕ) (i : ι) (hmi : m i ≠ 0) :
    (m - Finsupp.single i 1).sum (fun _ e => e) + 1 = m.sum (fun _ e => e) := by
  rw [← add_tsub_single m i hmi, Finsupp.sum_add_index'] <;> simp

/-- **偏导数严格降次**：非零偏导数的总次数严格小于原多项式的总次数。 -/
theorem totalDegree_pderiv_lt {P : MvPolynomial ι U} {i : ι}
    (h : MvPolynomial.pderiv i P ≠ 0) :
    (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  classical
  have hd : 0 < P.totalDegree := by
    by_contra h0
    have h0' : P.totalDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hP : P = MvPolynomial.C (P.coeff 0) :=
      (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp h0'
    exact h (by rw [hP]; simp)
  have hsum : MvPolynomial.pderiv i P
      = ∑ m ∈ P.support,
          MvPolynomial.pderiv i (MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [map_sum]
  have hterm : ∀ m ∈ P.support,
      (MvPolynomial.pderiv i (MvPolynomial.monomial m (P.coeff m))).totalDegree
        ≤ P.totalDegree - 1 := by
    intro m hm
    rw [MvPolynomial.pderiv_monomial]
    by_cases hmi : m i = 0
    · rw [hmi, Nat.cast_zero, mul_zero, MvPolynomial.monomial_zero]
      exact Nat.zero_le _
    · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      show (m - Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree - 1
      have hsum_eq := sum_tsub_single_add_one m i hmi
      have hmd : m.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
      omega
  rw [hsum]
  calc (∑ m ∈ P.support,
        MvPolynomial.pderiv i (MvPolynomial.monomial m (P.coeff m))).totalDegree
      ≤ P.support.sup
          (fun m => (MvPolynomial.pderiv i
            (MvPolynomial.monomial m (P.coeff m))).totalDegree) :=
        MvPolynomial.totalDegree_finsetSum _ _
    _ ≤ P.totalDegree - 1 := Finset.sup_le hterm
    _ < P.totalDegree := Nat.sub_lt hd (by norm_num)

/-! ## 常数偏导的刚性 -/

/-- **常数偏导 ⇒ 线性 + `p` 次幂**：若每个偏导数都是常数，则
`P = ∑ c_i X_i + B^p`（`c_i ∈ U`，`B ∈ R`）。 -/
theorem exists_linear_add_pow_of_pderiv_const {p : ℕ} [CharP U p] [PerfectField U]
    [Fact p.Prime] [Fintype ι] [DecidableEq ι] {P : MvPolynomial ι U}
    (h : ∀ i, ∃ q : U, MvPolynomial.pderiv i P = MvPolynomial.C q) :
    ∃ (c : ι → U) (B : MvPolynomial ι U),
      P = (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) + B ^ p := by
  classical
  set c : ι → U := fun i => P.coeff (Finsupp.single i 1) with hc
  set L : MvPolynomial ι U := ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i with hL
  have hcoeff_lin : ∀ m : ι →₀ ℕ,
      L.coeff m = ∑ i, if Finsupp.single i 1 = m then c i else 0 := by
    intro m
    rw [hL, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, mul_ite, mul_one, mul_zero]
  have hcoeff_lin_e : ∀ j, L.coeff (Finsupp.single j 1) = c j := by
    intro j
    rw [hcoeff_lin]
    have h1 : (∑ i, if Finsupp.single i 1 = Finsupp.single j 1 then c i else 0) = c j := by
      rw [Finset.sum_eq_single
        (f := fun i => if Finsupp.single i 1 = Finsupp.single j 1 then c i else 0) j]
      · simp
      · intro i _ hij
        rw [if_neg]
        intro heq
        rcases (Finsupp.single_eq_single_iff i j 1 1).mp heq with ⟨hij', _⟩ | ⟨h1, _⟩
        · exact hij hij'
        · exact absurd h1 one_ne_zero
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    exact h1
  have hcoeff_lin_ne : ∀ m, (∀ j, m ≠ Finsupp.single j 1) → L.coeff m = 0 := by
    intro m hm
    rw [hcoeff_lin]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro heq
    exact hm i heq.symm
  have hdiv : ∀ m ∈ (P - L).support, ∀ i, p ∣ m i := by
    intro m hm i
    by_contra hpi
    have hmi : m i ≠ 0 := fun h0 => hpi (h0 ▸ dvd_zero p)
    have hmcoeff : (P - L).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    by_cases hsingle : ∃ j, m = Finsupp.single j 1
    · obtain ⟨j, rfl⟩ := hsingle
      rw [MvPolynomial.coeff_sub ι (Finsupp.single j 1) P L, hcoeff_lin_e j] at hmcoeff
      have hcj : P.coeff (Finsupp.single j 1) = c j := rfl
      rw [hcj] at hmcoeff
      exact hmcoeff (sub_self _)
    · push_neg at hsingle
      have hPL : (P - L).coeff m = P.coeff m := by
        rw [MvPolynomial.coeff_sub ι m P L, hcoeff_lin_ne m hsingle, sub_zero]
      have hPm : P.coeff m ≠ 0 := by
        rw [hPL] at hmcoeff
        exact hmcoeff
      obtain ⟨q, hq⟩ := h i
      have h1 := MvPolynomial.coeff_pderiv (i := i) P (m - Finsupp.single i 1)
      rw [hq] at h1
      have hne : m - Finsupp.single i 1 ≠ 0 := by
        intro h0
        apply hsingle i
        ext j
        by_cases hj : j = i
        · rw [hj]
          have h0i : ((m - Finsupp.single i 1 : ι →₀ ℕ)) i = 0 := by
            have := congrArg (fun x : ι →₀ ℕ => x i) h0
            simpa using this
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same] at h0i
          simp [show m i = 1 by omega]
        · have h0j : ((m - Finsupp.single i 1 : ι →₀ ℕ)) j = 0 := by
            have := congrArg (fun x : ι →₀ ℕ => x j) h0
            simpa using this
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj] at h0j
          rw [Finsupp.single_eq_of_ne hj]
          exact h0j
      have hCq : (MvPolynomial.C q : MvPolynomial ι U).coeff
          (m - Finsupp.single i 1) = 0 := by
        rw [MvPolynomial.coeff_C, if_neg]
        intro h0
        exact hne h0.symm
      rw [hCq] at h1
      rw [add_tsub_single m i hmi, tsub_single_apply_add_one m i hmi] at h1
      have hcast : ((m i : ℕ) : U) ≠ 0 :=
        fun h0 => hpi ((CharP.cast_eq_zero_iff U p (m i)).mp h0)
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact hPm h2
      · exact hcast h2
  obtain ⟨B, hB⟩ := exists_eq_pow_of_dvd_coeff hdiv
  exact ⟨c, B, by rw [← hB, ← hL]; abel⟩

/-! ## 线性化下降（Pellarin 命题 1.1 的代数核心） -/

/-- **线性化下降**：非恒定扭转特征多项式经「偏导数 + `p` 次根」迭代，产生
形如 `∑ c_i X_i + B^p` 的特征多项式，且线性部分系数不全为零。 -/
theorem exists_linear_add_pow_eigen {p : ℕ} [CharP U p] [PerfectField U] [Fact p.Prime]
    [Fintype ι] [DecidableEq ι] (σ : U ≃+* U) (A B : ι → U) (hA : ∀ i, A i ≠ 0)
    (P : MvPolynomial ι U) (hP : ∀ q : U, P ≠ MvPolynomial.C q) (c : U)
    (hc : IsEigenWith σ A B c P) :
    ∃ (c' : ι → U) (B' : MvPolynomial ι U) (q : U),
      (∃ i, c' i ≠ 0) ∧
      IsEigenWith σ A B q ((∑ i, MvPolynomial.C (c' i) * MvPolynomial.X i) + B' ^ p) := by
  classical
  suffices h : ∀ n, ∀ P : MvPolynomial ι U, P.totalDegree = n →
      (∀ q : U, P ≠ MvPolynomial.C q) → ∀ c : U, IsEigenWith σ A B c P →
      ∃ (c' : ι → U) (B' : MvPolynomial ι U) (q : U),
        (∃ i, c' i ≠ 0) ∧
        IsEigenWith σ A B q ((∑ i, MvPolynomial.C (c' i) * MvPolynomial.X i) + B' ^ p) by
    exact h P.totalDegree P rfl hP c hc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hdeg hP c hc
    by_cases hconst : ∀ i, ∃ q : U, MvPolynomial.pderiv i P = MvPolynomial.C q
    · obtain ⟨c', B', hPB⟩ := exists_linear_add_pow_of_pderiv_const hconst
      by_cases hc' : ∃ i, c' i ≠ 0
      · refine ⟨c', B', c, hc', ?_⟩
        rw [← hPB]
        exact hc
      · push_neg at hc'
        have hL0 : (∑ i, MvPolynomial.C (c' i) * MvPolynomial.X i) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hc' i, map_zero, zero_mul]
        have hpow : P = B' ^ p := by rw [hPB, hL0, zero_add]
        have hB'nonconst : ∀ q : U, B' ≠ MvPolynomial.C q := by
          intro q hq
          exact hP (q ^ p) (by rw [hpow, hq, MvPolynomial.C_pow])
        have hB'ne : B' ≠ 0 := fun h0 => hB'nonconst 0 (by rw [h0, map_zero])
        have hdegB : B'.totalDegree < n := by
          have hdegP : P.totalDegree = p * B'.totalDegree := by
            rw [hpow, totalDegree_pow_eq B' hB'ne]
          have hpos : 0 < B'.totalDegree := by
            by_contra h0
            have h0' : B'.totalDegree = 0 := Nat.eq_zero_of_not_pos h0
            exact hB'nonconst _ ((MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp h0')
          have hpp : 1 < p := (Fact.out : p.Prime).one_lt
          calc B'.totalDegree = 1 * B'.totalDegree := (one_mul _).symm
            _ < p * B'.totalDegree := Nat.mul_lt_mul_of_pos_right hpp hpos
            _ = n := by rw [← hdegP]; exact hdeg
        have hB'eigen : IsEigenWith σ A B ((frobeniusEquiv U p).symm c) B' := by
          apply isEigenWith_pthRoot
          rw [← hpow]
          exact hc
        exact ih B'.totalDegree hdegB B' rfl hB'nonconst _ hB'eigen
    · push_neg at hconst
      obtain ⟨i, hi⟩ := hconst
      have hFne : MvPolynomial.pderiv i P ≠ 0 :=
        fun h0 => hi 0 (by rw [h0]; exact (map_zero _).symm)
      have hdegF : (MvPolynomial.pderiv i P).totalDegree < n := by
        rw [← hdeg]
        exact totalDegree_pderiv_lt hFne
      have hFeigen : IsEigenWith σ A B (c / A i) (MvPolynomial.pderiv i P) :=
        isEigenWith_pderiv hc i (hA i)
      exact ih _ hdegF _ rfl hi _ hFeigen

end Kubota
end FormalDerivativeSchanuel
