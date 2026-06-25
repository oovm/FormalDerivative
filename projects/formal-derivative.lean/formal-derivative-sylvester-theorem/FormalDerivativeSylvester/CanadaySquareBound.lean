import FormalDerivativeSylvester.SquareDivisibilityBound

/-!
# Canaday 平方因子的次数下界

加强弱版同度排斥：若 `Q² ∣ S(P,2n)` 且 `Q≠P`，则实际上必有
`Q² ∣ derivative P`。否则由 `Q² ∣ S'=P'E` 可得 `Q ∣ E`，
而 `Q ∣ S` 与配对恒等式会迫使 `Q ∣ P^(2n)`，矛盾。
由于 `deg P'<deg P`，于是 `2deg Q ≤ deg P'<deg P`。

因此，若 `m>1` 且 `S(P,2n)=Q^m*C`，就有文献 Lemma 2.2 的
`deg P>2deg Q`。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- `Q ∣ S(P,2n)` 与 `Q ∣ E(P,n)` 不能同时成立，否则 `Q=P`。 -/
theorem eq_self_of_dvd_geomSum_and_evenGeomSum
    {P Q : F2Poly} (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q)
    (n : ℕ) (hQdvdS : Q ∣ geomSum P (2 * n))
    (hQdvdE : Q ∣ evenGeomSum P n) : False := by
  have hQprime := prime_of_irreducible hQ
  have hQdvdPair : Q ∣ (1 + P) * evenGeomSum P n := hQdvdE.mul_left (1 + P)
  have hIdentity := geomSum_two_mul_eq_one_add_mul_evenGeomSum_add_pow P n
  have hQdvdPow : Q ∣ P ^ (2 * n) := by
    have hsub : Q ∣ geomSum P (2 * n) - (1 + P) * evenGeomSum P n :=
      dvd_sub hQdvdS hQdvdPair
    rwa [hIdentity, add_sub_cancel_left] at hsub
  have hQdvdP : Q ∣ P := hQprime.dvd_of_dvd_pow hQdvdPow
  have hassoc : Associated Q P := (hQ.dvd_irreducible_iff_associated hP).mp hQdvdP
  have hQP : Q = P := eq_of_monic_of_associated hQM hPM hassoc
  exact hPQ hQP.symm

/-- **加强的平方因子结构引理。** 若 `Q² ∣ S(P,2n)` 且 `Q≠P`，
则 `Q² ∣ P'`。 -/
theorem square_dvd_derivative_of_square_dvd_geomSum_two_mul
    {P Q : F2Poly} (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q)
    (n : ℕ) (hQsq : Q ^ 2 ∣ geomSum P (2 * n)) :
    Q ^ 2 ∣ derivative P := by
  have hQprime := prime_of_irreducible hQ
  have hQdvdS : Q ∣ geomSum P (2 * n) :=
    dvd_trans (dvd_pow_self Q (by omega)) hQsq
  have hQ2Sder : Q ^ 2 ∣ derivative (geomSum P (2 * n)) := by
    obtain ⟨C, hC⟩ := hQsq
    refine ⟨derivative C, ?_⟩
    rw [hC, derivative_mul, derivative_pow_of_even Q ⟨1, by omega⟩]
    ring
  rw [derivative_geomSum_two_mul] at hQ2Sder
  have hQprod : Q ^ 2 ∣ derivative P * evenGeomSum P n := hQ2Sder
  have hQprod1 : Q ∣ derivative P * evenGeomSum P n :=
    dvd_trans (dvd_pow_self Q (by omega)) hQprod
  have hQnotE : ¬ Q ∣ evenGeomSum P n := by
    intro hQE
    exact eq_self_of_dvd_geomSum_and_evenGeomSum
      hP hPM hQ hQM hPQ n hQdvdS hQE
  have hQD : Q ∣ derivative P :=
    (hQprime.dvd_or_dvd hQprod1).resolve_right hQnotE
  obtain ⟨H, hH⟩ := hQD
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have hdiv : Q * Q ∣ Q * (H * evenGeomSum P n) := by
    calc
      Q * Q = Q ^ 2 := by ring
      _ ∣ derivative P * evenGeomSum P n := hQprod
      _ = (Q * H) * evenGeomSum P n := by rw [hH]
      _ = Q * (H * evenGeomSum P n) := by ring
  have hQHE : Q ∣ H * evenGeomSum P n :=
    (mul_dvd_mul_iff_left hQ0).mp hdiv
  have hQH : Q ∣ H := (hQprime.dvd_or_dvd hQHE).resolve_right hQnotE
  obtain ⟨K, hK⟩ := hQH
  refine ⟨K, ?_⟩
  calc
    derivative P = Q * H := hH
    _ = Q * (Q * K) := by rw [hK]
    _ = Q ^ 2 * K := by ring

/-- **Canaday/Lemma 2.2 的次数结论。** `Q² ∣ S(P,2n)` 时
`deg P>2deg Q`。 -/
theorem natDegree_gt_two_of_square_dvd_geomSum_two_mul
    {P Q : F2Poly} (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q)
    (n : ℕ) (_hn : 0 < n) (hQsq : Q ^ 2 ∣ geomSum P (2 * n)) :
    2 * Q.natDegree < P.natDegree := by
  have hQ2P' := square_dvd_derivative_of_square_dvd_geomSum_two_mul
    hP hPM hQ hQM hPQ n hQsq
  have hP'ne : derivative P ≠ 0 := derivative_ne_zero_of_irreducible hP
  have hdegQ2 : (Q ^ 2).natDegree ≤ (derivative P).natDegree :=
    natDegree_le_of_dvd hQ2P' hP'ne
  have hPpos := natDegree_pos_of_monic_irreducible hP hPM
  have hP'lt : (derivative P).natDegree < P.natDegree :=
    natDegree_derivative_lt (Nat.ne_of_gt hPpos)
  rw [natDegree_pow] at hdegQ2
  omega

/-- 文献 Lemma 2.2 的乘积形式：`m>1` 且 `Q^m*C=S(P,2n)` 时，
`deg P>2deg Q`。 -/
theorem natDegree_gt_two_of_pow_mul_eq_geomSum_two_mul
    {P Q C : F2Poly} {n m : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q)
    (_hn : 0 < n) (hm : 1 < m)
    (hEq : geomSum P (2 * n) = Q ^ m * C) :
    2 * Q.natDegree < P.natDegree := by
  have hQ2pow : Q ^ 2 ∣ Q ^ m := pow_dvd_pow Q (by omega)
  have hQ2prod : Q ^ 2 ∣ Q ^ m * C := dvd_mul_of_dvd_left hQ2pow C
  have hQ2S : Q ^ 2 ∣ geomSum P (2 * n) := by
    rw [hEq]
    exact hQ2prod
  exact natDegree_gt_two_of_square_dvd_geomSum_two_mul
    hP hPM hQ hQM hPQ n _hn hQ2S

/-- 局部三幂方程中，首个目标的指数大于一会迫使 `deg P>2deg Q`。 -/
theorem canaday_first_exponent_bound_of_geomSum_eq_three_pow
    {P Q R S : F2Poly} {n u v w : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q)
    (hn : 0 < n) (hu : 1 < u)
    (hEq : geomSum P (2 * n) = Q ^ u * R ^ v * S ^ w) :
    2 * Q.natDegree < P.natDegree := by
  apply natDegree_gt_two_of_pow_mul_eq_geomSum_two_mul
    hP hPM hQ hQM hPQ hn hu (C := R ^ v * S ^ w)
  rw [hEq]
  ring

/-- 局部三幂方程中，第二个目标的指数大于一会迫使 `deg P>2deg R`。 -/
theorem canaday_second_exponent_bound_of_geomSum_eq_three_pow
    {P Q R S : F2Poly} {n u v w : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hR : Irreducible R) (hRM : R.Monic) (hPR : P ≠ R)
    (hn : 0 < n) (hv : 1 < v)
    (hEq : geomSum P (2 * n) = Q ^ u * R ^ v * S ^ w) :
    2 * R.natDegree < P.natDegree := by
  apply natDegree_gt_two_of_pow_mul_eq_geomSum_two_mul
    hP hPM hR hRM hPR hn hv (C := Q ^ u * S ^ w)
  rw [hEq]
  ring

/-- 局部三幂方程中，第三个目标的指数大于一会迫使 `deg P>2deg S`。 -/
theorem canaday_third_exponent_bound_of_geomSum_eq_three_pow
    {P Q R S : F2Poly} {n u v w : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hS : Irreducible S) (hSM : S.Monic) (hPS : P ≠ S)
    (hn : 0 < n) (hw : 1 < w)
    (hEq : geomSum P (2 * n) = Q ^ u * R ^ v * S ^ w) :
    2 * S.natDegree < P.natDegree := by
  apply natDegree_gt_two_of_pow_mul_eq_geomSum_two_mul
    hP hPM hS hSM hPS hn hw (C := Q ^ u * R ^ v)
  rw [hEq]
  ring

end

end FormalDerivativeSylvester
