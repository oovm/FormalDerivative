import FormalDerivativeSylvester.DerivativeDegreeBounds

/-!
# 平方因子的次数排斥（Canaday 次数引理的弱形式）

若 `Q² ∣ S(P,2n)` 且 `deg Q ≥ deg P`，则不可能。
证明只用导数与配对恒等式：
`S(P,2n)=(1+P)E(P,n)+P^(2n)`，其中 `E(P,n)=∑_{j<n}P^(2j)`。
由 `Q²∣S` 得 `Q∣S'=P'E`；次数给 `Q∤P'`，故 `Q∣E`，
进而 `Q∣P^(2n)`，这与 `Q≠P` 矛盾。

它弱于文献的 `deg P>2deg Q`，但足以排除同度情形的高次幂。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 奇偶项配对恒等式。 -/
theorem geomSum_two_mul_eq_one_add_mul_evenGeomSum_add_pow
    (P : F2Poly) (n : ℕ) :
    geomSum P (2 * n) = (1 + P) * evenGeomSum P n + P ^ (2 * n) := by
  induction n with
  | zero => simp [geomSum, evenGeomSum]
  | succ n ih =>
      have hrec : geomSum P (2 * (n + 1)) =
          geomSum P (2 * n) + P ^ (2 * n + 1) + P ^ (2 * n + 2) := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega,
          show 2 * n + 2 = (2 * n + 1) + 1 by omega, geomSum_succ,
          show 2 * n + 1 = (2 * n) + 1 by omega, geomSum_succ]
      rw [hrec, ih, evenGeomSum_succ]
      rw [show (P ^ 2) ^ n = P ^ (2 * n) by rw [pow_mul]]
      ring

/-- `Q²∣S` 时必有 `Q∣S'`。 -/
theorem dvd_derivative_of_square_dvd {Q S : F2Poly} (hQ : Irreducible Q)
    (hQsq : Q ^ 2 ∣ S) : Q ∣ derivative S := by
  obtain ⟨C, hC⟩ := hQsq
  have hder : derivative S = Q ^ 2 * derivative C := by
    rw [hC, derivative_mul, derivative_pow_of_even Q ⟨1, by omega⟩]
    ring
  rw [hder]
  exact ⟨Q * derivative C, by ring⟩

/-- **同度（或更大度数）平方因子排斥。** 若 `Q≠P`、`deg Q≥deg P`，
则 `Q²` 不整除 `S(P,2n)`。 -/
theorem not_square_dvd_geomSum_two_mul_of_natDegree_le
    {P Q : F2Poly} (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q)
    (hdeg : P.natDegree ≤ Q.natDegree) (n : ℕ)
    (hn : 0 < n) : ¬ Q ^ 2 ∣ geomSum P (2 * n) := by
  intro hQsq
  have hQprime := prime_of_irreducible hQ
  have hQdvdS : Q ∣ geomSum P (2 * n) := dvd_trans (dvd_pow_self Q (by omega)) hQsq
  have hQdvdSder : Q ∣ derivative (geomSum P (2 * n)) :=
    dvd_derivative_of_square_dvd hQ hQsq
  rw [derivative_geomSum_two_mul] at hQdvdSder
  have hP'ne : derivative P ≠ 0 := derivative_ne_zero_of_irreducible hP
  have hPdeg := natDegree_pos_of_monic_irreducible hP hPM
  have hP'deg : (derivative P).natDegree < P.natDegree :=
    natDegree_derivative_lt (Nat.ne_of_gt hPdeg)
  have hQnotP' : ¬ Q ∣ derivative P := by
    intro hQdvdP'
    have hle := natDegree_le_of_dvd hQdvdP' hP'ne
    omega
  have hQdvdE : Q ∣ evenGeomSum P n :=
    (hQprime.dvd_or_dvd hQdvdSder).resolve_left hQnotP'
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

/-- 同度互异素数的平方不整除局部和。 -/
theorem not_square_dvd_geomSum_two_mul_of_same_degree
    {P Q : F2Poly} (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q)
    (hdeg : P.natDegree = Q.natDegree) (n : ℕ) (hn : 0 < n) :
    ¬ Q ^ 2 ∣ geomSum P (2 * n) :=
  not_square_dvd_geomSum_two_mul_of_natDegree_le
    hP hPM hQ hQM hPQ hdeg.le n hn

end

end FormalDerivativeSylvester
