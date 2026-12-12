import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Nonvanishing of a Hermite–Padé system at every nonzero point

The row conditions are finite polynomial jet identities.  They force
the entire determinant, including its leading scalar.
-/

noncomputable section

namespace FormalDerivativeSchanuel.PadeWitness

open Polynomial Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable (A : Matrix ι ι K[X]) (n : ℕ)

/-- Matrix of coefficients at the common degree bound. -/
def top : Matrix ι ι K := A.map (fun p => p.coeff n)

private theorem degree_bound (h : ∀ i j, (A i j).natDegree ≤ n) :
    A.det.natDegree ≤ Fintype.card ι * n := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc
    _ ≤ ∑ _i : ι, n := Finset.sum_le_sum (fun i _ => h (σ i) i)
    _ = _ := by simp

theorem det_top_coeff (h : ∀ i j, (A i j).natDegree ≤ n) :
    A.det.coeff (Fintype.card ι * n) = (top A n).det := by
  rw [Matrix.det_apply, Matrix.det_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hc : (∏ i, A (σ i) i).coeff (Fintype.card ι * n) = ∏ i, top A n (σ i) i := by
    simpa only [Finset.card_univ, top, Matrix.map_apply] using
      (coeff_prod_of_natDegree_le Finset.univ (fun i => A (σ i) i) n (fun i _ => h (σ i) i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul, one_smul, hc]
  · rw [hs, Units.neg_smul, Units.neg_smul, one_smul, one_smul, coeff_neg, hc]

/-- A common zero jet with one coordinate equal to one forces the same
divisibility on the determinant, by the adjugate identity. -/
theorem dvd_det_of_jet {v : ι → K[X]} {k : ι} (hk : v k = 1)
    {q : K[X]} (h : ∀ i, q ∣ (A *ᵥ v) i) : q ∣ A.det := by
  have hv : q ∣ (A.adjugate *ᵥ (A *ᵥ v)) k :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, hk, mul_one] at hv
  exact hv

/-- At maximal jet order the determinant has no other factor. -/
theorem det_eq_monomial (hdeg : ∀ i j, (A i j).natDegree ≤ n)
    {v : ι → K[X]} {k : ι} (hk : v k = 1)
    (hjet : ∀ i, X ^ (Fintype.card ι * n) ∣ (A *ᵥ v) i) :
    A.det = C (top A n).det * X ^ (Fintype.card ι * n) := by
  have hd := dvd_det_of_jet A hk hjet
  have hu := degree_bound A n hdeg
  have hc := det_top_coeff A n hdeg
  ext r
  rw [coeff_C_mul_X_pow]
  split_ifs with he
  · rwa [he]
  rcases lt_or_gt_of_ne he with hr | hr
  · obtain ⟨p, hp⟩ := hd
    rw [hp, mul_comm, coeff_mul_X_pow']
    simp [hr.not_ge]
  · exact coeff_eq_zero_of_natDegree_lt (hu.trans_lt hr)

/-- The test vector need not be exponential, or even algebraic. -/
theorem exists_nonzero_at (hdeg : ∀ i j, (A i j).natDegree ≤ n)
    {v : ι → K[X]} {k : ι} (hk : v k = 1)
    (hjet : ∀ i, X ^ (Fintype.card ι * n) ∣ (A *ᵥ v) i)
    (ht : (top A n).det ≠ 0) {a : K} (ha : a ≠ 0)
    {w : ι → K} (hw : w ≠ 0) :
    ∃ i, (∑ j, (A i j).eval a * w j) ≠ 0 := by
  let B := (evalRingHom a).mapMatrix A
  have hd : B.det ≠ 0 := by
    unfold B
    rw [← RingHom.map_det, det_eq_monomial A n hdeg hk hjet]
    change eval a _ ≠ 0
    rw [eval_mul, eval_C, eval_pow, eval_X]
    exact mul_ne_zero ht (pow_ne_zero _ ha)
  by_contra! h
  apply hw
  apply Matrix.eq_zero_of_mulVec_eq_zero hd
  funext i
  exact h i

/-- Specialization to the powers of a proposed algebraic exponential value. -/
theorem exists_nonzero_powers {s : ℕ}
    (P : Matrix (Fin (s + 1)) (Fin (s + 1)) K[X])
    (hdeg : ∀ i j, (P i j).natDegree ≤ n)
    {v : Fin (s + 1) → K[X]} (h0 : v 0 = 1)
    (hjet : ∀ i, X ^ ((s + 1) * n) ∣ (P *ᵥ v) i)
    (ht : (top P n).det ≠ 0) {a : K} (ha : a ≠ 0) (b : K) :
    ∃ i, (∑ j : Fin (s + 1), (P i j).eval a * b ^ j.val) ≠ 0 := by
  refine exists_nonzero_at P n hdeg h0 (by simpa using hjet) ht ha
    (w := fun j => b ^ j.val) ?_
  intro h
  have := congrFun h 0
  simp at this

end FormalDerivativeSchanuel.PadeWitness
