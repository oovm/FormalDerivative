import FormalDerivativeSzpiro.MarkedPairTest

/-! Keep one coefficient vector for all Taylor readings, including
orders divisible by the residue characteristic. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial
variable {R : Type*} [CommRing R] {d : ℕ}

noncomputable def jetPoly (a : Fin (d+1) → R) : R[X] :=
  ∑ i, a i • (X : R[X]) ^ i.val

theorem jet_poly_degree (a : Fin (d+1) → R) : (jetPoly a).natDegree ≤ d := by
  unfold jetPoly
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_smul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.le_of_lt_succ i.isLt))

theorem jet_poly_coeff {P : R[X]} (hP : P.natDegree ≤ d) :
    jetPoly (fun i : Fin (d+1) => P.coeff i.val) = P := by
  unfold jetPoly
  simp only [smul_eq_C_mul]
  rw [← Finset.sum_range (fun i => C (P.coeff i) * X ^ i)]
  exact (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hP)).symm

theorem jet_poly_read (a : Fin (d+1) → R) (z : R) (k : ℕ) :
    eval z (hasseDeriv k (jetPoly a)) =
      ∑ i, a i * eval z (hasseDeriv k ((X : R[X]) ^ i.val)) := by
  unfold jetPoly
  rw [map_sum]
  change evalRingHom z (∑ i, hasseDeriv k (a i • (X : R[X]) ^ i.val)) = _
  rw [map_sum]
  simp only [coe_evalRingHom]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, eval_smul, smul_eq_mul]

end FormalDerivative.Szpiro.FieldProfile.Line
