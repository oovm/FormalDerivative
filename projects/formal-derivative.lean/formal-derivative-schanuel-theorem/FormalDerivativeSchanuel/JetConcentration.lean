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

/-- The same initial lift and the same terminal zero permit a single
surviving row at any prescribed index. All other rows vanish componentwise,
so the construction works simultaneously for every choice of weights. -/
theorem concentrate
    (h : ∀ j < N, X ^ N ∣ (∑ i, R j i * g i) - X ^ j)
    (hd : ∀ j < N, ∀ i, (R j i).natDegree ≤ d) (ha : a ≠ 0)
    {p : ℕ} (hp : p < N) :
    ∃ V : ℕ → ι → K[X], V 0 = R 0 ∧ (∀ i, V N i = 0) ∧
      (∀ j ≤ N, X ^ N ∣ (∑ i, V j i * g i) - X ^ j) ∧
      ∀ k < N, (X ^ N ∣ ∑ i, row V k i * g i) ∧ ∀ i,
        (row V k i).natDegree ≤ d + 2 ∧
        (row V k i).eval a = if k = p then a ^ (p+1) * (R 0 i).eval a else 0 := by
  obtain ⟨U, huN, hu⟩ := vanishing_section h hd ha
  let c (j : ℕ) : K := if j ≤ p then a ^ j else 0
  let V (j : ℕ) (i : ι) := U j i + C (c j) * (R 0 i - U 0 i)
  have h0 : 0 < N := Nat.zero_lt_of_lt hp
  have hV (j : ℕ) (hj : j ≤ N) : X ^ N ∣ (∑ i, V j i * g i) - X ^ j := by
    have hid : (∑ i, V j i * g i) - X ^ j =
        ((∑ i, U j i * g i) - X ^ j) + C (c j) *
        (((∑ i, R 0 i * g i) - X ^ 0) - ((∑ i, U 0 i * g i) - X ^ 0)) := by
      simp only [V, add_mul, mul_assoc, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hid]
    exact dvd_add (hu j hj).1 (dvd_mul_of_dvd_right
      (dvd_sub (h 0 h0) (hu 0 h0.le).1) _)
  have hdeg (j : ℕ) (hj : j ≤ N) (i : ι) : (V j i).natDegree ≤ d + 1 := by
    refine (natDegree_add_le _ _).trans (max_le ((hu j hj).2 i).2 (natDegree_mul_le.trans ?_))
    rw [natDegree_C, zero_add]
    exact (natDegree_sub_le _ _).trans (max_le ((hd 0 h0 i).trans (Nat.le_succ _))
      ((hu 0 h0.le).2 i).2)
  have hev (j : ℕ) (hj : j ≤ N) (i : ι) :
      (V j i).eval a = c j * (R 0 i).eval a := by
    simp only [V, eval_add, eval_mul, eval_C, eval_sub, ((hu j hj).2 i).1,
      ((hu 0 h0.le).2 i).1, sub_zero, zero_add]
  refine ⟨V, ?_, ?_, hV, ?_⟩
  · funext i
    simp [V, c]
  · intro i
    simp [V, c, huN, hp.not_ge]
  · intro k hk
    refine ⟨contact hV hk, fun i => ⟨degree_le (hdeg k hk.le i) (hdeg (k+1) hk i), ?_⟩⟩
    rw [row, eval_sub, eval_mul, eval_X, hev k hk.le, hev (k+1) hk]
    rcases lt_trichotomy k p with hlt | rfl | hgt
    · simp only [c, ite_eq_left hlt.le, ite_eq_left (show k + 1 ≤ p from hlt),
        ite_eq_right hlt.ne, pow_succ]
      ring
    · simp [c, pow_succ, mul_comm, mul_assoc]
    · simp [c, hgt.not_ge, show ¬ k + 1 ≤ p by omega, hgt.ne']

end FormalDerivativeSchanuel.JetLift
