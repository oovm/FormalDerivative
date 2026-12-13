import FormalDerivativeSzpiro.MarkedForwardPrice
import FormalDerivativeSzpiro.MarkedTestBudget

/-! Once the test budget has been reserved, the coefficients of the
earlier row alone must cover the height of a strictly later point. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Height
open scoped Classical WithZero

variable {K I B A : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I]
variable [DecidableEq B] {n m d T : ℕ} {δ H C E F : ℝ}

noncomputable def testReserve (K : Type*) [Field K] [NumberField K] (C E F : ℝ) : ℝ :=
  C * (E + (totalWeight K : ℝ) * Real.log 2) + totalWeight K * (F+C)

def forwardGrowth (d m T : ℕ) (δ : ℝ) (w z : Fin n → K)
    (u : Fin n → A → B → I → K) (a₀ : A) (P : Fin n → B → I → K[X]) : Prop :=
  ∃ j t, j < t ∧ ∃ c b, ∃ k < m, k ≤ d ∧
    (∑ i, u t a₀ b i * eval (z t) (hasseDeriv k (P j c i))) ≠ 0 ∧
    T * joint (w t) + δ * (T * markedHeight (w t)) < logHeight (rowCoeffs d (P j c))

theorem forward_growth {w z : Fin n → K} {u : Fin n → A → B → I → K} {a₀ : A}
    {P : Fin n → B → I → K[X]} (hP : forwardRows d m z u a₀ P)
    (hp : forwardPrice d m T δ H w z u a₀ P)
    (hz : ∀ j, logHeight₁ (z j) ≤ E) (hd : (d:ℝ) ≤ C*T)
    (hF : Real.log (Fintype.card I) ≤ F*T) (hH : testReserve K C E F ≤ H) :
    forwardGrowth d m T δ w z u a₀ P := by
  obtain ⟨j,t,hjt,c,b,k,hk,he,hh⟩ := hp
  have hkd : k ≤ d := by
    by_contra! h
    apply he
    apply Finset.sum_eq_zero
    intro i _
    rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ ((hP.1 j c i).trans_lt h),eval_zero,mul_zero]
  have htest := (row_test_uniform (hz t) hkd hd (Fintype.card_pos (α := I)) hF).trans
    (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg T))
  exact ⟨j,t,hjt,c,b,k,hk,hkd,he,by linarith only [hh,htest]⟩

end FormalDerivative.Szpiro.FieldProfile.Line
