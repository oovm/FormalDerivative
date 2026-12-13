import FormalDerivativeSzpiro.MarkedPointPrice
import FormalDerivativeSzpiro.MarkedPointBudget

/-! Keep the nonzero mixed reading and the cost of that very same row.
The loss endpoint and the degree are chosen before the prime. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial NumberField Height
open scoped Classical WithZero

variable {K I A B S V : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I]
variable [Fintype A] [Fintype V] [Fintype B] [DecidableEq B] {n d m H T : ℕ}

def pointPaid (d m : ℕ) (z : Fin n → V → K) (u : Fin n → A → B → I → K)
    (f : Fin n → AbsoluteValue K ℝ → ℝ) (E : Fin n → ℝ)
    (P : Fin n → B → I → MvPolynomial V K) : Prop :=
  ∃ j t, j < t ∧ ∃ c b, ∃ k : V →₀ ℕ, k.degree < m ∧ ∃ w : K, w ≠ 0 ∧
    (∀ a, (pointTranslate (z t) (∑ i, C (u t a b i) * P j c i)).coeff k = w) ∧
    -placeSum (f t) ≤ logHeight (pointTable (d+1) (P j c)) +
      (totalWeight K : ℝ) * (d * (Real.log 2 + E t)) +
      (totalWeight K : ℝ) * Real.log (Fintype.card I * ((pointIndices V (d+1)).card : ℝ))

theorem point_priced_fork (ι : S → V) {C₀ ρ l : ℝ}
    (hbud : pointBudget (Fintype.card V) H T d m C₀ ρ l)
    (hH : 0 < H) (hn : Fintype.card I * H ^ Fintype.card V < n * Fintype.card B)
    (z : Fin n → V → 𝓞 K) (u : Fin n → A → B → I → 𝓞 K) (a₀ : A)
    (E : Fin n → ℝ) (hE : ∀ t, 0 ≤ E t)
    (hz : ∀ t (v : InfinitePlace K) i, v (z t i : K) ≤ Real.exp (E t))
    (f : Fin n → AbsoluteValue K ℝ → ℝ) (hf : ∀ t, finiteTerms (f t))
    (hu : ∀ t b (v : AbsoluteValue K ℝ), ∃ a, ∀ i, v (u t a b i : K) ≤ Real.exp (f t v)) :
    let Z := fun j i => (z j i : K)
    let U := fun j a b i => (u j a b i : K)
    ((∃ P, pointForward d (m+1) Z U a₀ P) ∧
      ∀ P, pointForward d (m+1) Z U a₀ P → pointPaid d (m+1) Z U f E P) ∨
    pointForwardHit ι d m z u a₀ := by
  rcases point_forward_fork ι hH hbud.2.1 hn z u a₀ with ⟨hs,hr⟩|h
  · refine Or.inl ⟨hs,?_⟩
    intro P hP
    obtain ⟨j,t,hjt,c,b,k,hk,w,hw,he⟩ := hr P hP
    exact ⟨j,t,hjt,c,b,k,hk,w,hw,he,point_read_price (hP.1 j c) (hE t) (hz t) k
      (fun a i => (u t a b i : K)) hw he (hf t) (hu t b)⟩
  · exact Or.inr h

end FormalDerivative.Szpiro.FieldProfile.Line
