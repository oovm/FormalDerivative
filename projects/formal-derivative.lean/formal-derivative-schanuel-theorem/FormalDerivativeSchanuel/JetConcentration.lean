import FormalDerivativeSchanuel.JetLift

/-!
# Moving the sole nonzero observation to a prescribed row

A section modulo X^N can be made to vanish at a nonzero point by
backward substitution. The cost is one degree, with no height bound.
-/

noncomputable section

namespace FormalDerivativeSchanuel.JetLift

open Polynomial

variable {K ι : Type*} [Field K] [Fintype ι]
    {R : ℕ → ι → K[X]} {g : ι → K[X]} {N d : ℕ} {a : K}

/-- At each index we can lift the same Taylor monomial while making
every component vanish at a. The terminal lift is exactly zero. -/
theorem vanishing_section
    (h : ∀ j < N, X ^ N ∣ (∑ i, R j i * g i) - X ^ j)
    (hd : ∀ j < N, ∀ i, (R j i).natDegree ≤ d) (ha : a ≠ 0) :
    ∃ U : ℕ → ι → K[X], (∀ i, U N i = 0) ∧
      ∀ j ≤ N, (X ^ N ∣ (∑ i, U j i * g i) - X ^ j) ∧
        ∀ i, (U j i).eval a = 0 ∧ (U j i).natDegree ≤ d + 1 := by
  classical
  let good (j : ℕ) (v : ι → K[X]) : Prop :=
    (X ^ N ∣ (∑ i, v i * g i) - X ^ j) ∧
      ∀ i, (v i).eval a = 0 ∧ (v i).natDegree ≤ d + 1
  have he (j : ℕ) (hj : j ≤ N) : ∃ v, good j v ∧ (j = N → ∀ i, v i = 0) := by
    induction hj using Nat.decreasingInduction with
    | self => exact ⟨0, by simp [good], by simp⟩
    | of_succ j hj ih =>
      obtain ⟨v, ⟨hv, hvd⟩, _⟩ := ih
      let b := C a⁻¹
      have hb : b.natDegree = 0 := natDegree_C _
      refine ⟨fun i => R j i + b * (v i - X * R j i), ⟨?_, ?_⟩, by omega⟩
      · have hid : (∑ i, (R j i + b * (v i - X * R j i)) * g i) - X ^ j =
            (∑ i, R j i * g i) - X ^ j +
            b * (((∑ i, v i * g i) - X ^ (j+1)) - X * ((∑ i, R j i * g i) - X ^ j)) := by
          simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [pow_succ]
          ring
        rw [hid]
        exact dvd_add (h j hj) (dvd_mul_of_dvd_right
          (dvd_sub hv (dvd_mul_of_dvd_right (h j hj) _)) _)
      · intro i
        constructor
        · simp only [b, eval_add, eval_mul, eval_C, eval_sub, eval_X, (hvd i).1]
          rw [zero_sub, mul_neg, ← mul_assoc, inv_mul_cancel₀ ha, one_mul, add_neg_cancel]
        · apply (natDegree_add_le _ _).trans
          refine max_le ((hd j hj i).trans (Nat.le_succ _)) (natDegree_mul_le.trans ?_)
          rw [hb, zero_add]
          apply (natDegree_sub_le _ _).trans
          refine max_le (hvd i).2 (natDegree_mul_le.trans ?_)
          rw [natDegree_X, add_comm]
          exact Nat.add_le_add_right (hd j hj i) _
  choose u hu using he
  let U (j : ℕ) := if hj : j ≤ N then u j hj else 0
  refine ⟨U, ?_, ?_⟩
  · simpa only [U, dite_eq_left le_rfl] using (hu N le_rfl).2 rfl
  · intro j hj
    change good j (U j)
    simpa only [U, dite_eq_left hj] using (hu j hj).1

end FormalDerivativeSchanuel.JetLift
