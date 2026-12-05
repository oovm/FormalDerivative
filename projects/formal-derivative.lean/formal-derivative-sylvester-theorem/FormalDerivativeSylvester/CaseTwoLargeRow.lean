import FormalDerivativeSylvester.DerivativeDegreeBounds

/-!
# Case 2 中不含 `S` 的 `R` 行

设 `deg P=deg Q<deg R`，且 `σ(R²)=P^u Q^v`。比较次数得
`2 deg R=(u+v)deg P`。按 `u,v` 的奇偶性检查右侧导数：
皆偶时导数为零；一奇一偶时，未消去的大因子次数已经与次数方程和
`deg P<deg R` 冲突；皆奇时得到 `2<u+v<4`，但奇数之和不可能为 `3`。
因此这种局部方程不存在。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 一奇一偶时，导数仍含有完整的 `P^(u-1)Q^v` 因子。 -/
theorem derivative_eq_pow_mul_derivative_of_odd_even
    {P Q : F2Poly} {u v : ℕ} (hu : Odd u) (hv : Even v) :
    derivative (P ^ u * Q ^ v) = P ^ (u - 1) * Q ^ v * derivative P := by
  rw [derivative_mul, derivative_pow_of_odd P hu, derivative_pow_of_even Q hv]
  ring

/-- `P^(u-1)Q^v` 的次数公式。 -/
theorem natDegree_pred_pow_mul_pow
    {P Q : F2Poly} (hP : P ≠ 0) (hQ : Q ≠ 0) (u v : ℕ) :
    (P ^ (u - 1) * Q ^ v).natDegree =
      (u - 1) * P.natDegree + v * Q.natDegree := by
  rw [natDegree_mul (pow_ne_zero _ hP) (pow_ne_zero _ hQ),
    natDegree_pow, natDegree_pow]

/-- **不含第三素位的大次数二次局部行不可能。** -/
theorem no_geomSum_two_eq_two_pow_of_degree_lt
    {P Q R : F2Poly} {u v : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (_hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (hEq : geomSum R 2 = P ^ u * Q ^ v) : False := by
  have hRderNe : derivative R ≠ 0 := derivative_ne_zero_of_irreducible hR
  have hRpos := natDegree_pos_of_monic_irreducible hR hRM
  have hRderLt : (derivative R).natDegree < R.natDegree :=
    natDegree_derivative_lt (Nat.ne_of_gt hRpos)
  have hδpos : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  have hdeg := geomSum_eq_three_pow_natDegree hR hRM hP hQ hR
    (by rw [hEq]; ring : geomSum R 2 = P ^ u * Q ^ v * R ^ 0)
  rw [Nat.zero_mul, add_zero, ← hPQdeg] at hdeg

  by_cases hu : Even u
  · by_cases hv : Even v
    · have hderEq := congrArg derivative hEq
      rw [derivative_geomSum_two, derivative_mul,
        derivative_pow_of_even P hu, derivative_pow_of_even Q hv] at hderEq
      exact hRderNe (by simpa using hderEq)
    · have hvOdd : Odd v := Nat.not_even_iff_odd.mp hv
      have hderEq := congrArg derivative hEq
      rw [derivative_geomSum_two] at hderEq
      have hderEq' : derivative R = Q ^ (v - 1) * P ^ u * derivative Q := by
        rw [hderEq, derivative_mul, derivative_pow_of_even P hu,
          derivative_pow_of_odd Q hvOdd]
        ring
      have hAdiv : Q ^ (v - 1) * P ^ u ∣ derivative R :=
        ⟨derivative Q, hderEq'⟩
      have hAdeg := natDegree_le_of_dvd hAdiv hRderNe
      rw [natDegree_mul (pow_ne_zero _ hQ.ne_zero) (pow_ne_zero _ hP.ne_zero),
        natDegree_pow, natDegree_pow, ← hPQdeg] at hAdeg
      have hvpred : v = (v - 1) + 1 := by
        obtain ⟨v0, hvEq⟩ := hvOdd
        omega
      rw [hvpred, Nat.add_mul, Nat.one_mul] at hdeg
      have hXlt : u * P.natDegree + (v - 1) * P.natDegree < R.natDegree := by
        omega
      omega
  · have huOdd : Odd u := Nat.not_even_iff_odd.mp hu
    by_cases hv : Even v
    · have hderEq : derivative R = derivative (P ^ u * Q ^ v) := by
        rw [← derivative_geomSum_two, hEq]
      have hderEq' : derivative R = P ^ (u - 1) * Q ^ v * derivative P := by
        rw [hderEq]
        exact derivative_eq_pow_mul_derivative_of_odd_even huOdd hv
      have hAdiv : P ^ (u - 1) * Q ^ v ∣ derivative R :=
        ⟨derivative P, hderEq'⟩
      have hAdeg := natDegree_le_of_dvd hAdiv hRderNe
      rw [natDegree_pred_pow_mul_pow hP.ne_zero hQ.ne_zero, ← hPQdeg] at hAdeg
      have hupred : u = (u - 1) + 1 := by
        obtain ⟨u0, huEq⟩ := huOdd
        omega
      rw [hupred, Nat.add_mul, Nat.one_mul] at hdeg
      have hXlt : (u - 1) * P.natDegree + v * P.natDegree < R.natDegree := by
        omega
      omega
    · have hvOdd : Odd v := Nat.not_even_iff_odd.mp hv
      have hlt := natDegree_lt_of_geomSum_two_eq_three_pow_odd_odd_even
        hR hRM hP hQ hR huOdd hvOdd (Even.zero)
        (by rw [hEq]; ring : geomSum R 2 = P ^ u * Q ^ v * R ^ 0)
      simp only [Nat.zero_mul, zero_add] at hlt
      rw [← hPQdeg] at hlt
      have hupred : u = (u - 1) + 1 := by
        obtain ⟨u0, huEq⟩ := huOdd
        omega
      have hvpred : v = (v - 1) + 1 := by
        obtain ⟨v0, hvEq⟩ := hvOdd
        omega
      have hdegUV : 2 * R.natDegree = (u + v) * P.natDegree := by
        rw [Nat.add_mul]
        exact hdeg
      rw [hupred, hvpred, Nat.add_mul, Nat.add_mul] at hdeg
      have hR2 : R.natDegree < 2 * P.natDegree := by omega
      have hsum_gt : 2 < u + v := by
        apply (Nat.mul_lt_mul_right hδpos).mp
        calc
          2 * P.natDegree < 2 * R.natDegree := by omega
          _ = (u + v) * P.natDegree := hdegUV
      have hsum_lt : u + v < 4 := by
        apply (Nat.mul_lt_mul_right hδpos).mp
        calc
          (u + v) * P.natDegree = 2 * R.natDegree := hdegUV.symm
          _ < 4 * P.natDegree := by omega
      obtain ⟨u0, huEq⟩ := huOdd
      obtain ⟨v0, hvEq⟩ := hvOdd
      omega

end

end FormalDerivativeSylvester
