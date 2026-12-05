import FormalDerivativeSylvester.CaseThreeA13a
import FormalDerivativeSylvester.CanadaySquareBound

set_option maxHeartbeats 6400000

/-!
# Case 3A13a 在 `a>1` 时的最终导数链

记 `H_a = 1+P+⋯+P^(a-1)`。由 `R=σ(P^{2a})` 与 `σ(R²)=Q^{2a-1}S` 求导可得
`H_a² P' = Q^{2a-2}(Q'S+QS')`。因为 `deg Q=deg P`，`Q` 与 `P'` 互素，
故 `Q^{a-1} ∣ H_a`。

若 `a` 为奇数，Canaday 次数引理把 `a>1` 逼到 `a=2`，矛盾；因此只需处理偶数 `a`。
此时 `H_a=(1+P)E(P,a/2)`，对 `1+P^a=(1+P)H_a` 求导并约去 `Q^{a-2}`，
模 `Q` 得 `Q ∣ M`，其中 `H_a=Q^{a-1}M`。于是 `Q^a ∣ H_a`，
代回原导数式得 `Q² ∣ Q'S+QS'`，再由 `Q` 与 `Q'` 互素得 `Q ∣ S`，矛盾。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid

noncomputable section

private theorem f2_two_eq_zero : (2 : F2Poly) = 0 := CharTwo.two_eq_zero

/-- 特征二中，偶数项子和正是前 `a` 项几何和的平方。 -/
theorem evenGeomSum_eq_geomSum_pred_sq (P : F2Poly) (a : ℕ) (ha : 0 < a) :
    evenGeomSum P a = (geomSum P (a - 1)) ^ 2 := by
  cases a with
  | zero => omega
  | succ n =>
      induction n with
      | zero => simp [evenGeomSum, geomSum]
      | succ n ih =>
          rw [show n + 1 + 1 = (n + 1) + 1 by omega, evenGeomSum_succ, ih (by omega)]
          have hpred : n + 1 - 1 = n := by omega
          have hpred' : n + 1 + 1 - 1 = n + 1 := by omega
          rw [hpred, hpred', geomSum_succ, add_sq]
          have hcross : 2 * geomSum P n * P ^ (n + 1) = 0 := by
            rw [f2_two_eq_zero]
            ring
          rw [hcross, add_zero]
          congr 1
          calc
            (P ^ 2) ^ (n + 1) = P ^ (2 * (n + 1)) := by rw [pow_mul]
            _ = P ^ ((n + 1) * 2) := by rw [Nat.mul_comm]
            _ = (P ^ (n + 1)) ^ 2 := by rw [pow_mul]

/-- `H_a = σ(P,a-1)` 的平方乘以 `P'` 是 `σ(P,2a)` 的导数。 -/
theorem derivative_geomSum_two_mul_eq_geomSum_pred_sq_mul_derivative
    (P : F2Poly) (a : ℕ) (ha : 0 < a) :
    derivative (geomSum P (2 * a)) = (geomSum P (a - 1)) ^ 2 * derivative P := by
  rw [derivative_geomSum_two_mul, evenGeomSum_eq_geomSum_pred_sq P a ha]
  ring

/-- `σ(R²)=Q^(2a-1)S` 的导数展开。 -/
theorem derivative_geomSum_two_eq_odd_three_pow_derivative
    {Q S R : F2Poly} {a : ℕ} (ha : 0 < a)
    (hE3 : geomSum R 2 = Q ^ (2 * a - 1) * S) :
    derivative R = Q ^ (2 * a - 2) * (derivative Q * S + Q * derivative S) := by
  have hOdd : Odd (2 * a - 1) := ⟨a - 1, by omega⟩
  have hpos : 0 < 2 * a - 1 := by omega
  rw [← derivative_geomSum_two, hE3, derivative_mul,
    derivative_pow_of_odd Q hOdd]
  have hpred : 2 * a - 1 - 1 = 2 * a - 2 := by omega
  rw [hpred]
  have hpow : Q ^ (2 * a - 1) = Q ^ (2 * a - 2) * Q := by
    rw [show 2 * a - 1 = (2 * a - 2) + 1 by omega, pow_succ]
  rw [hpow]
  ring

/-- 同度互异素数 `Q` 不整除 `P'`，且 `Q` 与 `P'` 互素。 -/
theorem coprime_Q_derivative_P_of_sameDegree
    {P Q : F2Poly} (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hPQdeg : P.natDegree = Q.natDegree) :
    IsCoprime Q (derivative P) := by
  have hP'ne : derivative P ≠ 0 := derivative_ne_zero_of_irreducible hP
  have hPpos := natDegree_pos_of_monic_irreducible hP hPM
  have hP'lt : (derivative P).natDegree < P.natDegree :=
    natDegree_derivative_lt (Nat.ne_of_gt hPpos)
  apply hQ.coprime_iff_not_dvd.mpr
  intro hQdvd
  have hle := natDegree_le_of_dvd hQdvd hP'ne
  have hQpos := natDegree_pos_of_monic_irreducible hQ hQM
  omega

/-- 由 `Q^{2n} ∣ H² P'` 且 `Q` 与 `P'` 互素得 `Q^n ∣ H`。 -/
theorem pow_pred_dvd_of_sq_mul_derivative
    {P Q H : F2Poly} {n : ℕ}
    (hQ : Irreducible Q) (hQp : IsCoprime Q (derivative P))
    (hdiv : Q ^ (2 * n) ∣ H ^ 2 * derivative P) :
    Q ^ n ∣ H := by
  by_cases hH0 : H = 0
  · subst H
    exact dvd_zero _
  have hQprime := prime_of_irreducible hQ
  have hQpowcop : IsCoprime (Q ^ (2 * n)) (derivative P) := hQp.pow_left
  have hdivH2 : Q ^ (2 * n) ∣ H ^ 2 :=
    hQpowcop.dvd_of_dvd_mul_right hdiv
  have hfin : FiniteMultiplicity Q H :=
    FiniteMultiplicity.of_not_isUnit hQprime.not_isUnit hH0
  have hfin2 : FiniteMultiplicity Q (H ^ 2) := hfin.pow hQprime
  have hle := hfin2.le_multiplicity_of_pow_dvd hdivH2
  rw [multiplicity_pow hQprime] at hle
  have hnle : n ≤ multiplicity Q H := by omega
  exact hfin.pow_dvd_iff_le_multiplicity.mpr hnle

/-- 同度且在零处为 `1` 的素数 `Q` 不整除 `P+1`。 -/
theorem not_dvd_add_one_of_sameDegree_eval_zero
    {P Q : F2Poly} (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hP0 : eval 0 P = 1) (hQ0 : eval 0 Q = 1) :
    ¬ Q ∣ P + 1 := by
  intro hQdvd
  have hQpos := natDegree_pos_of_monic_irreducible hQ hQM
  have hdegP1 : (P + 1).natDegree = P.natDegree := by
    rw [natDegree_add_one]
  have hP1M : (P + 1).Monic := by
    apply hPM.add_of_left
    apply degree_lt_degree
    rw [natDegree_one]
    omega
  have hQeq : P + 1 = Q :=
    eq_of_monic_of_dvd_of_natDegree_le hQM hP1M hQdvd (by omega)
  have heval := congrArg (eval (0 : ZMod 2)) hQeq
  simp only [eval_add, eval_one, hP0, hQ0] at heval
  exact zero_ne_one heval

/-- `(P+1)(1+P+⋯+P^{a-1})=P^a+1` 在特征二中的形式。 -/
theorem add_one_mul_geomSum_pred_eq_pow_add_one (P : F2Poly) {a : ℕ} (ha : 0 < a) :
    (P + 1) * geomSum P (a - 1) = P ^ a + 1 := by
  have hid := sub_one_mul_geomSum_eq_pow_succ_sub_one P (a - 1)
  have haEq : a - 1 + 1 = a := by omega
  rw [haEq] at hid
  simpa only [CharTwo.sub_eq_add] using hid

/-- 从 `Q^{e+2} ∣ Q^e K` 消去非零的 `Q^e`，得到 `Q²∣K`。 -/
theorem square_dvd_of_pow_mul_dvd_pow_mul
    {Q K : F2Poly} (hQ : Irreducible Q) (e : ℕ)
    (hdiv : Q ^ (e + 2) ∣ Q ^ e * K) : Q ^ 2 ∣ K := by
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have hQE0 : Q ^ e ≠ 0 := pow_ne_zero e hQ0
  have hpow : Q ^ (e + 2) = Q ^ e * Q ^ 2 := by
    rw [pow_add]
  rw [hpow] at hdiv
  exact (mul_dvd_mul_iff_left hQE0).mp hdiv

/-- **3A13a 在 `a>1` 时的局部方程终结器。** -/
theorem no_case3A13a_a_gt_one_of_local_eq
    {P Q R S : F2Poly} {a : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hQS : Q ≠ S)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hP0 : eval 0 P = 1) (hQ0 : eval 0 Q = 1)
    (ha : 1 < a)
    (hE1 : geomSum P (2 * a) = R)
    (hE3 : geomSum R 2 = Q ^ (2 * a - 1) * S) : False := by
  have ha0 : 0 < a := by omega
  have hHderP := derivative_geomSum_two_mul_eq_geomSum_pred_sq_mul_derivative P a ha0
  have hHderQ := derivative_geomSum_two_eq_odd_three_pow_derivative ha0 hE3
  have hRderP : derivative R = (geomSum P (a - 1)) ^ 2 * derivative P := by
    rw [← hE1]
    exact hHderP
  let H := geomSum P (a - 1)
  let K := derivative Q * S + Q * derivative S
  have hDer : H ^ 2 * derivative P = Q ^ (2 * a - 2) * K := by
    rw [← hRderP, hHderQ]
  have hQp : IsCoprime Q (derivative P) :=
    coprime_Q_derivative_P_of_sameDegree hP hPM hQ hQM hPQdeg
  have hpow2 : 2 * a - 2 = 2 * (a - 1) := by omega
  have hdiv : Q ^ (2 * (a - 1)) ∣ H ^ 2 * derivative P := by
    rw [← hpow2]
    exact ⟨K, hDer⟩
  have hQH : Q ^ (a - 1) ∣ H := pow_pred_dvd_of_sq_mul_derivative hQ hQp hdiv
  obtain ⟨M, hM⟩ := hQH
  have hHM : H = Q ^ (a - 1) * M := hM

  by_cases haOdd : Odd a
  · obtain ⟨n, hn⟩ := haOdd
    have haEq : a = 2 * n + 1 := hn
    have hn0 : 0 < n := by omega
    have hnEq : a - 1 = 2 * n := by omega
    have hEq : geomSum P (2 * n) = Q ^ (2 * n) * M := by
      rw [← hnEq]
      exact hHM
    have hcan := natDegree_gt_two_of_pow_mul_eq_geomSum_two_mul
      hP hPM hQ hQM hPQ hn0 (m := 2 * n) (C := M) (by omega) hEq
    omega

  · have haEven : Even a := by
      rcases Nat.even_or_odd a with h | h
      · exact h
      · exact (haOdd h).elim
    obtain ⟨n, hn⟩ := haEven
    have haEq : a = 2 * n := by omega
    have haEven' : Even a := ⟨n, by omega⟩
    have hn0 : 0 < n := by omega
    have ha1odd : Odd (a - 1) := ⟨n - 1, by omega⟩
    have hpowPred : Q ^ (a - 1) = Q ^ (a - 2) * Q := by
      rw [show a - 1 = (a - 2) + 1 by omega, pow_succ]
    have hHder : derivative H =
        Q ^ (a - 2) * (derivative Q * M + Q * derivative M) := by
      rw [hHM, derivative_mul, derivative_pow_of_odd Q ha1odd]
      have hpred : a - 1 - 1 = a - 2 := by omega
      rw [hpred, hpowPred]
      ring

    have hId := add_one_mul_geomSum_pred_eq_pow_add_one P ha0
    change (P + 1) * H = P ^ a + 1 at hId
    have hzero : derivative ((P + 1) * H) = 0 := by
      rw [hId, derivative_add, derivative_pow_of_even P haEven', derivative_one, add_zero]
    rw [derivative_mul] at hzero
    have hP1der : derivative (P + 1) = derivative P := by
      rw [derivative_add, derivative_one, add_zero]
    rw [hP1der, hHder, hHM] at hzero
    have hfactor : derivative P * (Q ^ (a - 1) * M) +
        (P + 1) * (Q ^ (a - 2) * (derivative Q * M + Q * derivative M)) =
        Q ^ (a - 2) * (derivative P * Q * M +
          (P + 1) * (derivative Q * M + Q * derivative M)) := by
      rw [hpowPred]
      ring
    rw [hfactor] at hzero
    have hQa2ne : Q ^ (a - 2) ≠ 0 := pow_ne_zero _ hQ.ne_zero
    have hBracket : derivative P * Q * M +
        (P + 1) * (derivative Q * M + Q * derivative M) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hQa2ne

    have hQdvdAll : Q ∣ derivative P * Q * M +
        (P + 1) * (derivative Q * M + Q * derivative M) := by
      rw [hBracket]
      exact dvd_zero Q
    have hQdvdFirst : Q ∣ derivative P * Q * M := by
      exact ⟨derivative P * M, by ring⟩
    have hQdvdLast : Q ∣ (P + 1) * (Q * derivative M) := by
      exact ⟨(P + 1) * derivative M, by ring⟩
    have hQdvdRest : Q ∣ derivative P * Q * M + (P + 1) * (Q * derivative M) :=
      dvd_add hQdvdFirst hQdvdLast
    have hmiddleEq : (P + 1) * derivative Q * M =
        (derivative P * Q * M +
          (P + 1) * (derivative Q * M + Q * derivative M)) -
        (derivative P * Q * M + (P + 1) * (Q * derivative M)) := by ring
    have hQdvdMid : Q ∣ (P + 1) * derivative Q * M := by
      rw [hmiddleEq]
      exact dvd_sub hQdvdAll hQdvdRest

    have hQcopQ' : IsCoprime Q (derivative Q) :=
      coprime_Q_derivative_P_of_sameDegree hQ hQM hQ hQM rfl
    have hQnotP1 : ¬ Q ∣ P + 1 :=
      not_dvd_add_one_of_sameDegree_eval_zero hP hPM hQ hQM hPQdeg hP0 hQ0
    have hQcopP1 : IsCoprime Q (P + 1) := hQ.coprime_iff_not_dvd.mpr hQnotP1
    have hQcopMid : IsCoprime Q ((P + 1) * derivative Q) :=
      hQcopP1.mul_right hQcopQ'
    have hQdvdMid' : Q ∣ ((P + 1) * derivative Q) * M := by
      simpa [mul_assoc] using hQdvdMid
    have hQMdvd : Q ∣ M := hQcopMid.dvd_of_dvd_mul_left hQdvdMid'

    have hQaDvdH : Q ^ a ∣ H := by
      calc
        Q ^ a = Q ^ (a - 1) * Q := by
          have hpow : Q ^ (a - 1) * Q = Q ^ a := by
            rw [← pow_succ]
            congr 1
            omega
          exact hpow.symm
        _ ∣ Q ^ (a - 1) * M := mul_dvd_mul_left (Q ^ (a - 1)) hQMdvd
        _ = H := hHM.symm
    have hQ2aDvdH2 : Q ^ (2 * a) ∣ H ^ 2 := by
      have h := pow_dvd_pow_of_dvd hQaDvdH 2
      simpa only [pow_mul, Nat.mul_comm] using h
    have hQ2aDvdDer : Q ^ (2 * a) ∣ Q ^ (2 * a - 2) * K := by
      rw [← hDer]
      exact hQ2aDvdH2.mul_right (derivative P)
    have hExponent : 2 * a = (2 * a - 2) + 2 := by omega
    rw [hExponent] at hQ2aDvdDer
    have hQ2K : Q ^ 2 ∣ K := square_dvd_of_pow_mul_dvd_pow_mul hQ (2 * a - 2) hQ2aDvdDer
    have hQK : Q ∣ K := dvd_trans (dvd_pow_self Q (by omega)) hQ2K
    have hQdvdQS' : Q ∣ Q * derivative S := dvd_mul_right Q (derivative S)
    have hQdvdQ'S : Q ∣ derivative Q * S := by
      have hsub : Q ∣ K - Q * derivative S := dvd_sub hQK hQdvdQS'
      simpa [K] using hsub
    have hQnotQ' : ¬ Q ∣ derivative Q := by
      have hcop : IsCoprime Q (derivative Q) := hQcopQ'
      intro h
      have hone : Q ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa using h)
      exact hQ.not_isUnit (isUnit_of_dvd_one hone)
    have hQdvdS : Q ∣ S := (prime_of_irreducible hQ).dvd_or_dvd hQdvdQ'S |>.resolve_left hQnotQ'
    have hassoc : Associated Q S := (hQ.dvd_irreducible_iff_associated hS).mp hQdvdS
    exact hQS (eq_of_monic_of_associated hQM hSM hassoc)

variable {P Q R S : F2Poly}
variable {a b c d : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) ≠ 0}
variable {a4 b3 b4 c4 : ℕ}

/-- **Case 3A13a 的完整排除。** 先调用数值约化；`a=1` 走模 `P` 的
五阶/三阶同余矛盾，`a>1` 走本文件的导数与 `Q`-幂次链。 -/
theorem no_case3A13a_local_system
    (hPerfect : OddPerfectPolynomial
      (P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d))) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (hRSlt : R.natDegree < S.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d)
    (hE1 : geomSum P (2 * a) = R)
    (hE2 : geomSum Q (2 * b) = P * S)
    (hE3 : geomSum R (2 * c) = Q ^ b3 * S)
    (hE4 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hPpow : P ∣ P ^ (2 * a) := dvd_pow_self P (by omega)
  have hPdvdF : P ∣ P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) :=
    hPpow.mul_right _
  have hQpow : Q ∣ Q ^ (2 * b) := dvd_pow_self Q (by omega)
  obtain ⟨U, hU⟩ := hQpow
  have hQdvdF : Q ∣ P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d)) := by
    refine ⟨P ^ (2 * a) * (U * R ^ (2 * c) * S ^ (2 * d)), ?_⟩
    rw [hU]
    ring
  have hP0 : eval 0 P = 1 := eval_zero_eq_one_of_dvd_odd hPerfect.odd hPdvdF
  have hQ0 : eval 0 Q = 1 := eval_zero_eq_one_of_dvd_odd hPerfect.odd hQdvdF
  obtain ⟨hd, hb, hc, hb4, hb3, ha4, hc4, hE1', hE2', hE3', hE4'⟩ :=
    case3A13a_reduced_system hPerfect hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS hPQdeg hPRlt hRSlt ha0 hb0 hc0 hd0
      hE1 hE2 hE3 hE4
  by_cases ha1 : a = 1
  · subst a
    exact no_case3A13a_a_one_of_local_eq hP hPM hQ hQM hPQdeg hP0 hQ0 hE1'
      (by simpa [hb] using hE2') (by simpa [hb3] using hE3')
      (by simpa [ha4, hb4, hc4] using hE4')
  · have haGt : 1 < a := by omega
    exact no_case3A13a_a_gt_one_of_local_eq hP hPM hQ hQM hS hSM hPQ hQS
      hPQdeg hP0 hQ0 haGt hE1' (by simpa [hb3] using hE3')

end

end FormalDerivativeSylvester
