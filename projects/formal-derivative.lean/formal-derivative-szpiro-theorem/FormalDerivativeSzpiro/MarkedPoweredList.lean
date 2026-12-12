import FormalDerivativeSzpiro.MarkedMatching

/-! A single separated list gives integral alternatives at every scale.
Strict height growth keeps the powered ratios distinct even in a number
field with nontrivial roots of unity. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]

def poweredRatio (T : ℕ) (z : K) : K := (rotate (-z)) ^ T

theorem ratio_window {δ B : ℝ} {S : Set K} {z : K} (hz : badPoint δ B S z) :
    markedHeight z - archError K ≤ logHeight₁ (rotate (-z)) ∧
    logHeight₁ (rotate (-z)) ≤ markedHeight z := by
  have hs : -z+1 ≠ 0 := by
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr hz.2.2.1.symm
  exact rotate_pair_height (neg_ne_zero.mpr hz.2.1) hs

theorem powered_list {δ : ℝ} (hd : 0 ≤ δ) (hf : ¬ SwitchBound K δ)
    {S : Set K} (hS : S.Finite) (B M b : ℝ) :
    ∃ (z : ℕ → K) (x y : ℕ → 𝓞 K),
      Function.Injective z ∧
      (∀ i, badPoint δ B S (z i) ∧ M < markedHeight (z i)) ∧
      (∀ i j, i < j → b * markedHeight (z i) < markedHeight (z j)) ∧
      (∀ i, (x i : K) ≠ 0 ∧ (y i : K) ≠ 0 ∧ (y i : K)/(x i : K) = rotate (-z i)) ∧
      ∀ T : ℕ, 0 < T → Function.Injective (fun i => poweredRatio T (z i)) ∧
        ∀ i, finiteTerms (lowerLog ((x i : K)^T) ((y i : K)^T)) ∧
          placeSum (lowerLog ((x i : K)^T) ((y i : K)^T)) + T * (joint (z i) + B) <
            -δ * (T * markedHeight (z i)) := by
  obtain ⟨z,hz,hi,hgap⟩ := bad_sequence hd hf hS B (max M (max 0 (archError K))) (max 2 b)
  choose x y hx hy he hs using fun i => bad_alternatives (hz i).1
  have pos (i : ℕ) := (max_lt_iff.mp (max_lt_iff.mp (hz i).2).2).1
  refine ⟨z,x,y,hi,fun i => ⟨(hz i).1,(max_lt_iff.mp (hz i).2).1⟩,?_,
    fun i => ⟨hx i,hy i,he i⟩,fun T hT => ⟨?_,fun i => hs i T hT⟩⟩
  · intro i j hij
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (pos i).le).trans_lt (hgap i j hij)
  · have inc : StrictMono (fun i => logHeight₁ (poweredRatio T (z i))) := by
      intro i j hij
      simp only [poweredRatio, logHeight₁_pow]
      apply mul_lt_mul_of_pos_left _ (show (0:ℝ) < T by exact_mod_cast hT)
      have h₂ := (mul_le_mul_of_nonneg_right (le_max_left (2:ℝ) b) (pos i).le).trans_lt (hgap i j hij)
      have ha := (max_lt_iff.mp (max_lt_iff.mp (hz i).2).2).2
      linarith only [h₂,ha,(ratio_window (hz i).1).2,(ratio_window (hz j).1).1]
    exact fun _ _ h => inc.injective (congrArg logHeight₁ h)

/-- One pair of polynomials has to meet all the ratios of a finite
prefix. The target may be chosen after the prefix and the scale. -/
theorem powered_matching {z : ℕ → K} (hz : Function.Injective z) {T : ℕ}
    (hr : Function.Injective (fun i => poweredRatio T (z i)))
    {n : ℕ} (m : Fin n → ℕ) (A B : Polynomial K)
    (h : ∀ i : Fin n, (Polynomial.X - Polynomial.C (z i))^(m i) ∣
      A - Polynomial.C (poweredRatio T (z i)) * B)
    (j : Fin n) (hj : 0 < m j) (hb : B.eval (z j) ≠ 0) :
    (∑ i, (m i - 1)) < A.natDegree + B.natDegree ∨
    (∑ i, if i = j then 0 else m i) ≤ B.natDegree := by
  rcases matching_budget (hz.comp Fin.val_injective) (hr.comp Fin.val_injective) h j hj hb with hl|hl
  · exact Or.inl hl
  · right
    refine le_trans (le_of_eq ?_) hl
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases he : i = j <;> simp [he]

end FormalDerivative.Szpiro.FieldProfile.Line
