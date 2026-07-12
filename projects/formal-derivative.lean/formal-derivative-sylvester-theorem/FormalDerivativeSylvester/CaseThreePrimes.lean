import FormalDerivativeSylvester.CanadaySquareBound
import FormalDerivativeSylvester.ExponentConservation
import FormalDerivativeSylvester.DerivativeDegreeBoundsRest
import FormalDerivativeSylvester.ThreePrimes

set_option maxHeartbeats 12800000

/-!
# 三个素因子的奇完全多项式：局部 Euler 系统

设原指数均为偶数，写作 `2*a,2*b,2*c`。三行局部和写成

* `σ(P,2a) = Q^u R^v`；
* `σ(Q,2b) = P^s R^t`；
* `σ(R,2c) = P^e Q^f`。

指数守恒是 `2a=s+e`、`2b=u+f`、`2c=v+t`。
在 `deg P=deg Q<deg R` 下，平方因子排斥给出 `u,v,s,t≤1`；
次数比较排除 `v=t=0`，故 `v=t=1` 且 `c=1`。最后逐一排除
`(u,s)` 的四种取值。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid Multiset

noncomputable section

variable {P Q R : F2Poly}

private theorem not_dvd_pow_of_distinct_irreducible
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic) (hPQ : P ≠ Q) (n : ℕ) :
    ¬ P ∣ Q ^ n := by
  intro hdvd
  have hPQdvd : P ∣ Q := (prime_of_irreducible hP).dvd_of_dvd_pow hdvd
  exact hPQ (eq_of_monic_of_associated hPM hQM
    ((hP.dvd_irreducible_iff_associated hQ).mp hPQdvd))

private theorem isCoprime_prime_mul_two_pow
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (b c : ℕ) :
    IsCoprime P (Q ^ b * R ^ c) := by
  apply (prime_of_irreducible hP).coprime_iff_not_dvd.mpr
  intro hdvd
  rcases (prime_of_irreducible hP).dvd_or_dvd hdvd with hQb | hRc
  · exact not_dvd_pow_of_distinct_irreducible hP hPM hQ hQM hPQ b hQb
  · exact not_dvd_pow_of_distinct_irreducible hP hPM hR hRM hPR c hRc

/-- 三素幂奇完全式中，`P` 的局部和只含 `Q,R`。 -/
theorem exists_geomSum_eq_two_pow_of_oddPerfect_three_pow
    (A B C : ℕ) {hF : P ^ A * (Q ^ B * R ^ C) ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ A * (Q ^ B * R ^ C)) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ∃ u v : ℕ, geomSum P A = Q ^ u * R ^ v := by
  let T := Q ^ B * R ^ C
  have hT0 : T ≠ 0 := mul_ne_zero (pow_ne_zero B hQ.ne_zero) (pow_ne_zero C hR.ne_zero)
  have hPT : IsCoprime P T :=
    isCoprime_prime_mul_two_pow hP hPM hQ hQM hR hRM hPQ hPR B C
  have hsupport : ∀ X ∈ normalizedFactors (geomSum P A), X = Q ∨ X = R := by
    intro X hXmem
    have hXT : X ∈ normalizedFactors T :=
      mem_normalizedFactors_R_of_mem_normalizedFactors_geomSum
        A hPerfect hP hPM hT0 hPT hXmem
    rw [show T = Q ^ B * R ^ C from rfl,
      normalizedFactors_two_pow hQ hQM hR hRM B C] at hXT
    simp only [mem_add, mem_replicate] at hXT
    exact hXT.imp (fun h => h.2) (fun h => h.2)
  exact eq_two_pow_of_support_subset hQ hQM hR hRM hQR
    (geomSum_ne_zero hP A) (geomSum_monic hP hPM A) hsupport

/-- `P` 素位的一般指数守恒：`A` 是另外两个局部和的 `P` -重数之和。 -/
theorem exponent_conservation_P_of_oddPerfect_three_pow
    (A B C : ℕ) {hF : P ^ A * (Q ^ B * R ^ C) ≠ 0}
    (hPerfect : OddPerfectPolynomial (P ^ A * (Q ^ B * R ^ C)) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    A = multiplicity P (geomSum Q B) + multiplicity P (geomSum R C) := by
  have hPa0 : P ^ A ≠ 0 := pow_ne_zero A hP.ne_zero
  have hQb0 : Q ^ B ≠ 0 := pow_ne_zero B hQ.ne_zero
  have hRc0 : R ^ C ≠ 0 := pow_ne_zero C hR.ne_zero
  have hQR0 : Q ^ B * R ^ C ≠ 0 := mul_ne_zero hQb0 hRc0
  have hPT : IsCoprime P (Q ^ B * R ^ C) :=
    isCoprime_prime_mul_two_pow hP hPM hQ hQM hR hRM hPQ hPR B C
  have hsum : monicDivisorSum (P ^ A * (Q ^ B * R ^ C)) hF =
      geomSum P A * (geomSum Q B * geomSum R C) := by
    rw [monicDivisorSum_primePow_mul hP hPM A hQR0 hPT,
      monicDivisorSum_two_pow hQ hQM hR hRM hQR B C hQR0]
  have hperfect' : geomSum P A * (geomSum Q B * geomSum R C) =
      P ^ A * (Q ^ B * R ^ C) := by
    rw [← hsum]
    exact hPerfect.perfect
  have hGQ0 : geomSum Q B ≠ 0 := geomSum_ne_zero hQ B
  have hGR0 : geomSum R C ≠ 0 := geomSum_ne_zero hR C
  have hmultF : multiplicity P (P ^ A * (Q ^ B * R ^ C)) = A := by
    rw [polynomialMultiplicity_mul P hP hPa0 hQR0,
      multiplicity_pow_self_of_prime (prime_of_irreducible hP),
      multiplicity_other_two_pow hQ hQM hR hRM hP hPM hPQ hPR B C, add_zero]
  have hmult := congrArg (multiplicity P) hperfect'
  rw [polynomialMultiplicity_mul P hP (geomSum_ne_zero hP A) (mul_ne_zero hGQ0 hGR0),
    polynomialMultiplicity_mul P hP hGQ0 hGR0,
    multiplicity_eq_zero_of_not_dvd (not_dvd_geomSum_self hP A), hmultF] at hmult
  simpa using hmult.symm

section LocalSystem

variable {a b c u v s t e f : ℕ}
variable {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c)) ≠ 0}

/-- 三行局部方程及其六个右侧指数。 -/
theorem exists_three_local_equations
    (hPerfect : OddPerfectPolynomial
      (P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c))) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ∃ u v s t e f : ℕ,
      geomSum P (2 * a) = Q ^ u * R ^ v ∧
      geomSum Q (2 * b) = P ^ s * R ^ t ∧
      geomSum R (2 * c) = P ^ e * Q ^ f := by
  obtain ⟨u, v, hEqP⟩ := exists_geomSum_eq_two_pow_of_oddPerfect_three_pow
    (2 * a) (2 * b) (2 * c) hPerfect hP hPM hQ hQM hR hRM hPQ hPR hQR
  let GQ := Q ^ (2 * b) * (P ^ (2 * a) * R ^ (2 * c))
  have hFGQ : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c)) = GQ := by ring
  have hGQ0 : GQ ≠ 0 := fun hz => hF (hFGQ.trans hz)
  have hPerfectQ : OddPerfectPolynomial GQ hGQ0 := hPerfect.cast hFGQ
  obtain ⟨s, t, hEqQ⟩ := exists_geomSum_eq_two_pow_of_oddPerfect_three_pow
    (2 * b) (2 * a) (2 * c) hPerfectQ
    hQ hQM hP hPM hR hRM (fun h => hPQ h.symm) hQR hPR
  let GR := R ^ (2 * c) * (P ^ (2 * a) * Q ^ (2 * b))
  have hFGR : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c)) = GR := by ring
  have hGR0 : GR ≠ 0 := fun hz => hF (hFGR.trans hz)
  have hPerfectR : OddPerfectPolynomial GR hGR0 := hPerfect.cast hFGR
  obtain ⟨e, f, hEqR⟩ := exists_geomSum_eq_two_pow_of_oddPerfect_three_pow
    (2 * c) (2 * a) (2 * b) hPerfectR
    hR hRM hP hPM hQ hQM (fun h => hPR h.symm) (fun h => hQR h.symm) hPQ
  exact ⟨u, v, s, t, e, f, hEqP, hEqQ, hEqR⟩

/-- 三个基素位的指数守恒：`2a=s+e`、`2b=u+f`、`2c=v+t`。 -/
theorem three_exponent_conservation_of_local_eq
    (hPerfect : OddPerfectPolynomial
      (P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c))) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hEqP : geomSum P (2 * a) = Q ^ u * R ^ v)
    (hEqQ : geomSum Q (2 * b) = P ^ s * R ^ t)
    (hEqR : geomSum R (2 * c) = P ^ e * Q ^ f) :
    2 * a = s + e ∧ 2 * b = u + f ∧ 2 * c = v + t := by
  have hconsP := exponent_conservation_P_of_oddPerfect_three_pow
    (2 * a) (2 * b) (2 * c) hPerfect hP hPM hQ hQM hR hRM hPQ hPR hQR
  rw [hEqQ, hEqR,
    multiplicity_P_two_pow hP hPM hR hRM hPR s t,
    multiplicity_P_two_pow hP hPM hQ hQM hPQ e f] at hconsP
  let GQ := Q ^ (2 * b) * (P ^ (2 * a) * R ^ (2 * c))
  have hFGQ : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c)) = GQ := by ring
  have hGQ0 : GQ ≠ 0 := fun hz => hF (hFGQ.trans hz)
  have hPerfectQ : OddPerfectPolynomial GQ hGQ0 := hPerfect.cast hFGQ
  have hconsQ := exponent_conservation_P_of_oddPerfect_three_pow
    (2 * b) (2 * a) (2 * c) hPerfectQ
    hQ hQM hP hPM hR hRM (fun h => hPQ h.symm) hQR hPR
  rw [hEqP, hEqR,
    multiplicity_P_two_pow hQ hQM hR hRM hQR u v,
    multiplicity_Q_two_pow hP hPM hQ hQM hPQ e f] at hconsQ
  let GR := R ^ (2 * c) * (P ^ (2 * a) * Q ^ (2 * b))
  have hFGR : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c)) = GR := by ring
  have hGR0 : GR ≠ 0 := fun hz => hF (hFGR.trans hz)
  have hPerfectR : OddPerfectPolynomial GR hGR0 := hPerfect.cast hFGR
  have hconsR := exponent_conservation_P_of_oddPerfect_three_pow
    (2 * c) (2 * a) (2 * b) hPerfectR
    hR hRM hP hPM hQ hQM (fun h => hPR h.symm) (fun h => hQR h.symm) hPQ
  rw [hEqP, hEqQ,
    multiplicity_Q_two_pow hQ hQM hR hRM hQR u v,
    multiplicity_Q_two_pow hP hPM hR hRM hPR s t] at hconsR
  exact ⟨hconsP, hconsQ, hconsR⟩

/-- 两素幂右侧的局部和次数公式。 -/
theorem geomSum_eq_two_pow_natDegree
    {X Y Z : F2Poly} {n m k : ℕ}
    (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hZ : Irreducible Z)
    (hEq : geomSum X n = Y ^ m * Z ^ k) :
    n * X.natDegree = m * Y.natDegree + k * Z.natDegree := by
  have hY0 : Y ≠ 0 := hY.ne_zero
  have hZ0 : Z ≠ 0 := hZ.ne_zero
  rw [← natDegree_geomSum hX hXM n, hEq,
    natDegree_mul (pow_ne_zero m hY0) (pow_ne_zero k hZ0),
    natDegree_pow, natDegree_pow]

/-- 三行局部方程的次数恒等式；前两行使用 `deg Q=deg P`。 -/
theorem three_pow_natDegree_equations_of_local_eq
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hEqP : geomSum P (2 * a) = Q ^ u * R ^ v)
    (hEqQ : geomSum Q (2 * b) = P ^ s * R ^ t)
    (hEqR : geomSum R (2 * c) = P ^ e * Q ^ f) :
    2 * a * P.natDegree = u * P.natDegree + v * R.natDegree ∧
      2 * b * P.natDegree = s * P.natDegree + t * R.natDegree ∧
      2 * c * R.natDegree = e * P.natDegree + f * P.natDegree := by
  have hdegP := geomSum_eq_two_pow_natDegree hP hPM hQ hR hEqP
  have hdegQ := geomSum_eq_two_pow_natDegree hQ hQM hP hR hEqQ
  have hdegR := geomSum_eq_two_pow_natDegree hR hRM hP hQ hEqR
  rw [← hPQdeg] at hdegP hdegQ hdegR
  exact ⟨hdegP, hdegQ, hdegR⟩

/-- 前两行四个指数均至多一。 -/
theorem three_P_Q_exponent_bounds
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b)
    (hEqP : geomSum P (2 * a) = Q ^ u * R ^ v)
    (hEqQ : geomSum Q (2 * b) = P ^ s * R ^ t) :
    u ≤ 1 ∧ v ≤ 1 ∧ s ≤ 1 ∧ t ≤ 1 := by
  have hEqP' : geomSum P (2 * a) = Q ^ u * R ^ v * R ^ 0 := by
    rw [hEqP]
    simp
  have hPbound := exponent_le_one_of_geomSum_eq_three_pow_degree_le
    hP hPM hQ hQM hR hRM hR hRM hPQ hPR hPR
    hPQdeg.le hPRlt.le hPRlt.le ha0 hEqP'
  have hQRle : Q.natDegree ≤ R.natDegree := by omega
  have hEqQ' : geomSum Q (2 * b) = P ^ s * R ^ t * R ^ 0 := by
    rw [hEqQ]
    simp
  have hQbound := exponent_le_one_of_geomSum_eq_three_pow_degree_le
    hQ hQM hP hPM hR hRM hR hRM
    (fun h => hPQ h.symm) hQR hQR hPQdeg.symm.le hQRle hQRle hb0 hEqQ'
  exact ⟨hPbound.1, hPbound.2.1, hQbound.1, hQbound.2.1⟩

/-- `v=t=1`，从而 `c=1`。 -/
theorem three_v_t_eq_one_and_c_eq_one
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (hconsR : 2 * c = v + t)
    (hdegP : 2 * a * P.natDegree = u * P.natDegree + v * R.natDegree)
    (hdegQ : 2 * b * P.natDegree = s * P.natDegree + t * R.natDegree)
    (hbounds : u ≤ 1 ∧ v ≤ 1 ∧ s ≤ 1 ∧ t ≤ 1) :
    v = 1 ∧ t = 1 ∧ c = 1 := by
  obtain ⟨hu1, hv1, hs1, ht1⟩ := hbounds
  have hδ : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  have hv : v = 1 := by
    by_contra hvne
    have hv0 : v = 0 := by omega
    have hu01 : u = 0 ∨ u = 1 := by omega
    rcases hu01 with hu0 | hu1
    · rw [hu0, hv0] at hdegP
      simp only [Nat.zero_mul, add_zero] at hdegP
      omega
    · rw [hu1, hv0, Nat.one_mul, Nat.zero_mul, add_zero] at hdegP
      omega
  have ht : t = 1 := by
    by_contra htne
    have ht0 : t = 0 := by omega
    have hs01 : s = 0 ∨ s = 1 := by omega
    rcases hs01 with hs0 | hs1
    · rw [hs0, ht0] at hdegQ
      simp only [Nat.zero_mul, add_zero] at hdegQ
      omega
    · rw [hs1, ht0, Nat.one_mul, Nat.zero_mul, add_zero] at hdegQ
      omega
  exact ⟨hv, ht, by omega⟩

/-- `(u,s)=(0,1)` 或 `(1,0)` 时，次数方程给出偶数等于奇数的矛盾。 -/
theorem no_three_mixed_u_s_degree
    (hP : Irreducible P) (hPM : P.Monic)
    {a b u s v t : ℕ} (ha0 : 0 < a) (hb0 : 0 < b)
    (hu : u = 0) (hs : s = 1) (hv : v = 1) (ht : t = 1)
    (hdegP : 2 * a * P.natDegree = u * P.natDegree + v * R.natDegree)
    (hdegQ : 2 * b * P.natDegree = s * P.natDegree + t * R.natDegree) : False := by
  have hδ : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  rw [hu, hv] at hdegP
  rw [hs, ht] at hdegQ
  simp only [Nat.zero_mul, Nat.one_mul, zero_add] at hdegP hdegQ
  have hcoeff : (2 * b) * P.natDegree = (2 * a + 1) * P.natDegree := by
    nlinarith
  have heq : 2 * b = 2 * a + 1 := Nat.mul_right_cancel hδ hcoeff
  omega

/-- `u=s=0` 时，`e,f` 都是偶数；`R²` 的三素幂右侧不可能有全偶指数。 -/
theorem no_three_00_all_even
    {P Q R : F2Poly} {a b c e f : ℕ}
    (hR : Irreducible R) (hc : c = 1)
    (hEqR : geomSum R (2 * c) = P ^ e * Q ^ f)
    (hconsP : 2 * a = s + e) (hconsQ : 2 * b = u + f)
    (hu : u = 0) (hs : s = 0) : False := by
  have he : Even e := ⟨a, by omega⟩
  have hf : Even f := ⟨b, by omega⟩
  have hEqR2 : geomSum R 2 = P ^ e * Q ^ f := by simpa [hc] using hEqR
  have hEqR3 : geomSum R 2 = P ^ e * Q ^ f * R ^ 0 := by
    rw [hEqR2]
    simp
  exact false_of_geomSum_two_eq_three_pow_all_even hR he hf ⟨0, rfl⟩ hEqR3

/-- `u=s=1` 时先由守恒与次数得 `e=f`、`D=eδ`；
导数下界迫使 `e=1`，随后 `P` 行次数与 `deg P<deg R` 矛盾。 -/
theorem no_three_11_derivative_degree
    {P Q R : F2Poly} {a b c u s v t e f : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b)
    (hc : c = 1) (hu : u = 1) (hs : s = 1) (hv : v = 1) (ht : t = 1)
    (hconsP : 2 * a = s + e) (hconsQ : 2 * b = u + f)
    (hdegP : 2 * a * P.natDegree = u * P.natDegree + v * R.natDegree)
    (hdegQ : 2 * b * P.natDegree = s * P.natDegree + t * R.natDegree)
    (hdegR : 2 * c * R.natDegree = e * P.natDegree + f * P.natDegree)
    (hEqR : geomSum R (2 * c) = P ^ e * Q ^ f) : False := by
  have hδ : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  have hab : a = b := by
    have hprod : 2 * a * P.natDegree = 2 * b * P.natDegree := by
      rw [hdegP, hdegQ, hu, hs, hv, ht]
    have h2a2b : 2 * a = 2 * b := Nat.mul_right_cancel hδ hprod
    omega
  have hef : e = f := by omega
  have hD : R.natDegree = e * P.natDegree := by
    rw [hc] at hdegR
    simp only [Nat.mul_one] at hdegR
    rw [hef] at hdegR
    nlinarith
  by_cases he1 : e = 1
  · rw [he1, Nat.one_mul] at hD
    omega
  · have hegt : 1 < e := by omega
    have hEqR2 : geomSum R 2 = P ^ e * Q ^ f := by simpa [hc] using hEqR
    have hEqR3 : geomSum R 2 = P ^ e * Q ^ f * R ^ 0 := by
      rw [hEqR2]
      simp
    have hder := natDegree_lt_of_geomSum_two_eq_three_pow_general
      hR hRM hP hQ hR hEqR3
    rw [← hPQdeg] at hder
    have hder' : (e - 1) * P.natDegree + (e - 1) * P.natDegree < R.natDegree := by
      simpa [hef] using hder
    rw [show (e - 1) * P.natDegree + (e - 1) * P.natDegree =
      2 * (e - 1) * P.natDegree by ring, hD] at hder'
    have hcoeff : e ≤ 2 * (e - 1) := by omega
    have hle : e * P.natDegree ≤ 2 * (e - 1) * P.natDegree :=
      Nat.mul_le_mul_right P.natDegree hcoeff
    exact (lt_irrefl (e * P.natDegree)) (lt_of_le_of_lt hle hder')

/-- 在 `deg P=deg Q<deg R` 下，三行局部系统的四种 `(u,s)` 全部矛盾。 -/
theorem no_three_local_system_same_degree
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (hconsP : 2 * a = s + e) (hconsQ : 2 * b = u + f)
    (hconsR : 2 * c = v + t)
    (hdegP : 2 * a * P.natDegree = u * P.natDegree + v * R.natDegree)
    (hdegQ : 2 * b * P.natDegree = s * P.natDegree + t * R.natDegree)
    (hdegR : 2 * c * R.natDegree = e * P.natDegree + f * P.natDegree)
    (hEqR : geomSum R (2 * c) = P ^ e * Q ^ f)
    (hbounds : u ≤ 1 ∧ v ≤ 1 ∧ s ≤ 1 ∧ t ≤ 1) : False := by
  obtain ⟨hv1, ht1, hc1⟩ := three_v_t_eq_one_and_c_eq_one
    hP hPM hQ hQM hR hRM hPQ hPR hQR hPQdeg hPRlt ha0 hb0 hc0
    hconsR hdegP hdegQ hbounds
  have hu : u = 0 ∨ u = 1 := by omega
  have hs : s = 0 ∨ s = 1 := by omega
  rcases hu with hu0 | hu1 <;> rcases hs with hs0 | hs1
  · exact no_three_00_all_even hR hc1 hEqR hconsP hconsQ hu0 hs0
  · exact no_three_mixed_u_s_degree hP hPM ha0 hb0 hu0 hs1 hv1 ht1 hdegP hdegQ
  · have hdegQ' : 2 * b * Q.natDegree = s * Q.natDegree + t * R.natDegree := by
      rw [← hPQdeg]
      exact hdegQ
    have hdegP' : 2 * a * Q.natDegree = u * Q.natDegree + v * R.natDegree := by
      rw [← hPQdeg]
      exact hdegP
    exact no_three_mixed_u_s_degree hQ hQM (a := b) (b := a)
      (u := s) (s := u) (v := t) (t := v) hb0 ha0 hs0 hu1 ht1 hv1 hdegQ' hdegP'
  · exact no_three_11_derivative_degree hP hPM hQ hQM hR hRM hPQdeg hPRlt ha0 hb0
      hc1 hu1 hs1 hv1 ht1 hconsP hconsQ hdegP hdegQ hdegR hEqR

/-- **三素因子局部排除的主定理。** 三个原指数均为正偶数，
且两个较小素数同度、最大素数次数严格更大时，不存在这样的奇完全多项式。 -/
theorem no_three_pow_oddPerfect
    {P Q R : F2Poly} {a b c : ℕ}
    {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c)) ≠ 0}
    (hPerfect : OddPerfectPolynomial
      (P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c))) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) : False := by
  obtain ⟨u, v, s, t, e, f, hEqP, hEqQ, hEqR⟩ :=
    exists_three_local_equations hPerfect hP hPM hQ hQM hR hRM hPQ hPR hQR
  obtain ⟨hconsP, hconsQ, hconsR⟩ := three_exponent_conservation_of_local_eq
    hPerfect hP hPM hQ hQM hR hRM hPQ hPR hQR hEqP hEqQ hEqR
  obtain ⟨hdegP, hdegQ, hdegR⟩ := three_pow_natDegree_equations_of_local_eq
    hP hPM hQ hQM hR hRM hPQdeg hEqP hEqQ hEqR
  have hbounds := three_P_Q_exponent_bounds
    hP hPM hQ hQM hR hRM hPQ hPR hQR hPQdeg hPRlt ha0 hb0 hEqP hEqQ
  exact no_three_local_system_same_degree
    hP hPM hQ hQM hR hRM hPQ hPR hQR hPQdeg hPRlt ha0 hb0 hc0
    hconsP hconsQ hconsR hdegP hdegQ hdegR hEqR hbounds

end LocalSystem

end

end FormalDerivativeSylvester
