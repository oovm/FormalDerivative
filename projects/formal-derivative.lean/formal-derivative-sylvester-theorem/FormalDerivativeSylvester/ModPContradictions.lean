import FormalDerivativeSylvester.SameDegreeReciprocity
import Mathlib.Algebra.CharP.Two

/-!
# Case 3A13a 中 `a=1` 的模 `P` 矛盾

由 `P∣Q³-1` 与 `P∣Q⁵-1` 得 `P∣Q²-1`。在特征二中
`Q²-1=Q²+1=(Q+1)²`，故素数 `P` 整除 `Q+1`。
`P,Q` 同次数且均首一不可约，只能有 `Q+1=P`；但二者在 `0` 处分别为 `0,1`，
矛盾。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid

noncomputable section

private theorem f2_two_eq_zero : (2 : F2Poly) = 0 := CharTwo.two_eq_zero

/-- 奇完全候选的任一支撑素数在 `0` 处取值为 `1`。 -/
theorem OddPerfectPolynomial.eval_zero_prime_eq_one
    {F P : F2Poly} {hF : F ≠ 0} (hPerfect : OddPerfectPolynomial F hF)
    (hPmem : P ∈ normalizedFactors F) : eval 0 P = 1 :=
  eval_zero_eq_one_of_dvd_odd hPerfect.odd (dvd_of_mem_normalizedFactors hPmem)

/-- 奇完全候选的任一支撑素数在 `1` 处取值为 `1`。 -/
theorem OddAtZeroOne.eval_one_eq_one_of_dvd
    {F D : F2Poly} (hOdd : OddAtZeroOne F) (hD : D ∣ F) : eval 1 D = 1 := by
  have hevalF : eval 1 F ≠ 0 := by
    intro hz
    apply hOdd.2
    have hroot : F.IsRoot 1 := hz
    have hdvd : (X - C 1 : F2Poly) ∣ F := Polynomial.dvd_iff_isRoot.mpr hroot
    simpa [CharTwo.sub_eq_add] using hdvd
  obtain ⟨E, hFE⟩ := hD
  rw [hFE, eval_mul] at hevalF
  have hDne : eval 1 D ≠ 0 := by
    intro hz
    apply hevalF
    rw [hz, zero_mul]
  have hv := (eval 1 D).val_lt
  have hval : (eval 1 D).val = 0 ∨ (eval 1 D).val = 1 := by omega
  rcases hval with hval0 | hval1
  · exfalso
    apply hDne
    rw [← ZMod.natCast_zmod_val (eval 1 D), hval0]
    rfl
  · rw [← ZMod.natCast_zmod_val (eval 1 D), hval1]
    rfl

/-- 若 `P∣Q³-1` 且 `P∣Q⁵-1`，则 `P∣Q²-1`。 -/
theorem dvd_sq_sub_one_of_dvd_cube_and_fifth
    {P Q : F2Poly} (h3 : P ∣ Q ^ 3 - 1) (h5 : P ∣ Q ^ 5 - 1) :
    P ∣ Q ^ 2 - 1 := by
  have hQ3mul : P ∣ Q ^ 2 * (Q ^ 3 - 1) := h3.mul_left (Q ^ 2)
  have hsub := dvd_sub h5 hQ3mul
  have heq : (Q ^ 5 - 1) - Q ^ 2 * (Q ^ 3 - 1) = Q ^ 2 - 1 := by ring
  rwa [heq] at hsub

/-- **3A13a Case 2 的最终矛盾。** -/
theorem no_dvd_cube_fifth_of_sameDegree_odd
    {P Q : F2Poly} (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hP0 : eval 0 P = 1) (hQ0 : eval 0 Q = 1)
    (h3 : P ∣ Q ^ 3 - 1) (h5 : P ∣ Q ^ 5 - 1) : False := by
  have hP2 := dvd_sq_sub_one_of_dvd_cube_and_fifth h3 h5
  have hP2' : P ∣ (Q + 1) ^ 2 := by
    have heq : Q ^ 2 - 1 = (Q + 1) ^ 2 := by
      rw [CharTwo.sub_eq_add, add_sq]
      have h2Q : (2 : F2Poly) * Q * 1 = 0 := by
        rw [f2_two_eq_zero]
        ring
      rw [h2Q]
      ring
    rwa [heq] at hP2
  have hP_Q1 : P ∣ Q + 1 := (prime_of_irreducible hP).dvd_of_dvd_pow hP2'
  have hQpos := natDegree_pos_of_monic_irreducible hQ hQM
  have hQ1ne : Q + 1 ≠ 0 := by
    intro hzero
    have hQ1 : Q = -1 := eq_neg_of_add_eq_zero_left hzero
    rw [CharTwo.neg_eq] at hQ1
    exact hQ.not_isUnit (hQ1 ▸ isUnit_one)
  have hdegQ1 : (Q + 1).natDegree = Q.natDegree := by rw [natDegree_add_one]
  have hQ1M : (Q + 1).Monic := by
    apply hQM.add_of_left
    apply degree_lt_degree
    rw [natDegree_one]
    omega
  have hPQ1 : Q + 1 = P :=
    eq_of_monic_of_dvd_of_natDegree_le hPM hQ1M hP_Q1 (by omega)
  have heval := congrArg (eval (0 : ZMod 2)) hPQ1
  simp only [eval_add, eval_one, hQ0, hP0] at heval
  exact zero_ne_one heval

/-- 一般等比和的乘法恒等式：`(X-1)σ(X,n)=X^(n+1)-1`。 -/
theorem sub_one_mul_geomSum_eq_pow_succ_sub_one (X : F2Poly) (n : ℕ) :
    (X - 1) * geomSum X n = X ^ (n + 1) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [geomSum_succ, mul_add, ih]
      ring

/-- **3A13a 在 `a=1` 时的局部方程终结器。** -/
theorem no_case3A13a_a_one_of_local_eq
    {P Q R S : F2Poly}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hP0 : eval 0 P = 1) (hQ0 : eval 0 Q = 1)
    (hE1 : geomSum P 2 = R)
    (hE2 : geomSum Q 4 = P * S)
    (hE3 : geomSum R 2 = Q * S)
    (hE4 : geomSum S 2 = P * Q ^ 3 * R) : False := by
  have hPRsub : P ∣ R - 1 := by
    rw [← hE1, geomSum_two_eq]
    exact ⟨P + 1, by ring⟩
  have hPRadd : P ∣ R + 1 := by
    rwa [← CharTwo.sub_eq_add]
  have hP_GR_sub : P ∣ geomSum R 2 - 1 := by
    rw [geomSum_two_eq]
    have heq : R ^ 2 + R + 1 - 1 = R * (R + 1) := by ring
    rw [heq]
    exact hPRadd.mul_left R
  rw [hE3] at hP_GR_sub
  have hQS3 : P ∣ (Q * S) ^ 3 - 1 :=
    dvd_trans hP_GR_sub (sub_one_dvd_pow_sub_one (Q * S) 3)
  have hP_GQ4 : P ∣ geomSum Q 4 := by
    rw [hE2]
    exact dvd_mul_right P S
  have hQ5 : P ∣ Q ^ 5 - 1 := by
    rw [← show 4 + 1 = 5 by omega, ← sub_one_mul_geomSum_eq_pow_succ_sub_one Q 4]
    exact hP_GQ4.mul_left (Q - 1)
  have hP_GS2 : P ∣ geomSum S 2 := by
    rw [hE4]
    exact ⟨Q ^ 3 * R, by ring⟩
  have hS3 : P ∣ S ^ 3 - 1 := by
    rw [← show 2 + 1 = 3 by omega, ← sub_one_mul_geomSum_eq_pow_succ_sub_one S 2]
    exact hP_GS2.mul_left (S - 1)
  have hQ3S3 : P ∣ Q ^ 3 * S ^ 3 - 1 := by
    simpa only [mul_pow] using hQS3
  have hQ3S3sub : P ∣ Q ^ 3 * (S ^ 3 - 1) := hS3.mul_left (Q ^ 3)
  have hQ3 : P ∣ Q ^ 3 - 1 := by
    have hsub := dvd_sub hQ3S3 hQ3S3sub
    have heq : Q ^ 3 * S ^ 3 - 1 - Q ^ 3 * (S ^ 3 - 1) = Q ^ 3 - 1 := by ring
    rwa [heq] at hsub
  exact no_dvd_cube_fifth_of_sameDegree_odd
    hP hPM hQ hQM hPQdeg hP0 hQ0 hQ3 hQ5

end

end FormalDerivativeSylvester
