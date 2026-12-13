import FormalDerivativeSzpiro.MarkedRowTriangular

/-! A jet of a scalar pairing is a linear functional on one bounded
coefficient table. Multiplication by a local power selects the diagonal. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial

variable {K I : Type*} [Field K] [Fintype I] {d m k : ℕ}

noncomputable def rowReader (d k : ℕ) (z : K) (v : I → K) :
    (I × Fin (d+1) → K) →ₗ[K] K where
  toFun a := ∑ i, v i * ∑ j : Fin (d+1), a (i,j) * rowTest d k z j
  map_add' a b := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' c a := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,← Finset.mul_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem row_reader_eval {P : I → K[X]} (hP : ∀ i, (P i).natDegree ≤ d)
    (k : ℕ) (z : K) (v : I → K) :
    rowReader d k z v (rowCoeffs d P) =
      (taylor z (∑ i, v i • P i)).coeff k := by
  rw [taylor_coeff]
  simp only [map_sum,map_smul,eval_finsetSum,eval_smul,smul_eq_mul]
  change (∑ i, v i * ∑ j : Fin (d+1), (P i).coeff j.val * rowTest d k z j) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := jet_poly_read (fun j : Fin (d+1) => (P i).coeff j.val) z k
  rw [jet_poly_coeff (hP i)] at h
  exact congrArg (fun x => v i * x) h.symm

theorem row_reader_diagonal (P : I → K[X]) (z : K) (v : I → K)
    (hP : ∀ i, ((X-C z)^k * P i).natDegree ≤ d) :
    rowReader d k z v (rowCoeffs d (fun i => (X-C z)^k * P i)) =
      ∑ i, v i * eval z (P i) := by
  rw [row_reader_eval hP]
  simp only [← mul_smul_comm,← Finset.mul_sum,taylor_mul,taylor_pow,taylor_X_sub_C]
  have h := coeff_X_pow_mul (taylor z (∑ i, v i • P i)) k 0
  simpa only [zero_add,add_zero,taylor_coeff_zero,eval_finsetSum,eval_smul,smul_eq_mul] using h

theorem row_reader_zero {P : I → K[X]} (hP : ∀ i, (P i).natDegree ≤ d)
    {z : K} {v : I → K} (hk : k < m) (h : (X-C z)^m ∣ ∑ i, v i • P i) :
    rowReader d k z v (rowCoeffs d P) = 0 := by
  rw [row_reader_eval hP]
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff] at h
  exact h k hk

end FormalDerivative.Szpiro.FieldProfile.Line
