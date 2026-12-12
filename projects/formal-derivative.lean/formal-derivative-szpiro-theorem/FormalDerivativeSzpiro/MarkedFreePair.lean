import FormalDerivativeSzpiro.MarkedFreeScale

/-! The three-point relation itself supplies a common rational interpolant.
The normalization fixes only the chosen target, not the other outputs. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial

variable {K A J : Type*} [Field K] [CommRing A] {f : A →+* K}
variable {z x y : J → A} {t : J} {T d : ℕ} {b : K}

theorem pair_value_iff :
    pairJets f d z x y (fun _ => 1) t ↔
      ∃ P Q : K[X], P.natDegree ≤ d ∧ Q.natDegree ≤ d ∧
        (∀ j, f (x j) * eval (f (z j)) P = f (y j) * eval (f (z j)) Q) ∧
        f (y t) * eval (f (z t)) Q = 1 := by
  simp only [pairJets, Nat.lt_one_iff, forall_eq, hasseDeriv_zero', ite_true]

theorem free_pair_upper (hd : T ≤ d) (ht : f (y t) * f (z t)^T ≠ 0)
    (hr : ∀ j, f (x j) * (b - f (z j))^T = f (y j) * f (z j)^T) :
    pairJets f d z x y (fun _ => 1) t := by
  let u := (f (y t) * f (z t)^T)⁻¹
  have hl : (C b - X).natDegree = 1 := by
    rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]
  apply pair_value_iff.mpr
  refine ⟨C u * (C b - X)^T, C u * X^T, ?_, ?_, ?_, ?_⟩
  · apply (natDegree_C_mul_le _ _).trans
    rwa [natDegree_pow, hl, mul_one]
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans hd)
  · intro j
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    rw [mul_left_comm, hr j, mul_left_comm]
  · simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [mul_left_comm]
    exact inv_mul_cancel₀ ht

end FormalDerivative.Szpiro.FieldProfile.Line
