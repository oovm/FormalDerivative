import FormalDerivativeSylvester.CaseThreeExponents
import FormalDerivativeSylvester.OddGeomSum

/-!
# Lemma 2.4 在四素因子局部系统中的零指数推论

若 `R=σ(P^{2a})`，则 `P` 不整除 `σ(R^{2c})`。因此当
`σ(R^{2c})=P^{a3}Q^{b3}S^{d3}` 时必有 `a3=0`。同理可得 `b3=0` 的版本。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- `R=σ(P^{2a})` 时，`P` 在 `R` 的局部几何和中的指数为零。 -/
theorem a3_eq_zero_of_geomSum_P_eq_R
    {P Q R S : F2Poly} {a c a3 b3 d3 : ℕ}
    (hP : Irreducible P) (_ha : 0 < a)
    (hE1 : geomSum P (2 * a) = R)
    (hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3) : a3 = 0 := by
  by_contra ha3
  have hPdvd : P ∣ geomSum R (2 * c) := by
    rw [hEqR]
    have hPpow : P ∣ P ^ a3 := dvd_pow_self P ha3
    have hPall : P ∣ P ^ a3 * (Q ^ b3 * S ^ d3) := hPpow.mul_right _
    simpa only [mul_assoc] using hPall
  have hnot : ¬ P ∣ geomSum R (2 * c) := by
    rw [← hE1]
    exact not_dvd_sum_geomSum_pow_odd hP (2 * a) c
  exact hnot hPdvd

/-- `R=σ(Q^{2b})` 时，`Q` 在 `R` 的局部几何和中的指数为零。 -/
theorem b3_eq_zero_of_geomSum_Q_eq_R
    {P Q R S : F2Poly} {b c a3 b3 d3 : ℕ}
    (hQ : Irreducible Q) (_hb : 0 < b)
    (hE2 : geomSum Q (2 * b) = R)
    (hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3) : b3 = 0 := by
  by_contra hb3
  have hQdvd : Q ∣ geomSum R (2 * c) := by
    rw [hEqR]
    have hQpow : Q ∣ Q ^ b3 := dvd_pow_self Q (by omega)
    have hQprod : Q ∣ P ^ a3 * Q ^ b3 * S ^ d3 := by
      have hPQ : Q ∣ P ^ a3 * Q ^ b3 := hQpow.mul_left (P ^ a3)
      exact hPQ.mul_right (S ^ d3)
    exact hQprod
  have hnot : ¬ Q ∣ geomSum R (2 * c) := by
    rw [← hE2]
    exact not_dvd_sum_geomSum_pow_odd hQ (2 * b) c
  exact hnot hQdvd

end

end FormalDerivativeSylvester
