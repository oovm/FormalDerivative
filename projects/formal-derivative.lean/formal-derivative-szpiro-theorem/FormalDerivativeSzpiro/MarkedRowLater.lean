import FormalDerivativeSzpiro.MarkedRowPacking

/-! Only forward differences are tested. An earlier decoder must pay
at a later node if no triangular system fits in the coefficient space. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Height
open scoped Classical WithZero

variable {K I B A : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I]
variable [Fintype B] [DecidableEq B] {n m d : ℕ}

theorem row_later_price (hm : 0 < m)
    (hn : Fintype.card I * (d+m) < n * (m * Fintype.card B))
    (z : Fin n → K) (u : Fin n → A → B → I → K) (a₀ : A)
    (P : Fin n → B → I → K[X]) (hd : ∀ j c i, (P j c i).natDegree ≤ d)
    (ht : ∀ j c b, ∑ i, u j a₀ b i * eval (z j) (P j c i) = if c = b then 1 else 0)
    (hdiff : ∀ j t, j < t → ∀ c b a, (X-C (z t))^m ∣
      ∑ i, (u t a b i - u t a₀ b i) • P j c i)
    (f : Fin n → AbsoluteValue K ℝ → ℝ) (hf : ∀ t, finiteTerms (f t))
    (hu : ∀ t b (v : AbsoluteValue K ℝ), ∃ a, ∀ i, v (u t a b i) ≤ Real.exp (f t v)) :
    ∃ j t, j < t ∧ ∃ c b, ∃ k < m,
      (∑ i, u t a₀ b i * eval (z t) (hasseDeriv k (P j c i))) ≠ 0 ∧
      -placeSum (f t) ≤ logHeight (rowCoeffs d (P j c)) + logHeight (rowTest d k (z t)) +
        (totalWeight K : ℝ) * Real.log (Fintype.card I * ((d:ℝ)+1)) := by
  by_contra h
  apply hn.not_ge
  refine row_packing_bound hm z (fun t => u t a₀) P hd ht ?_
  intro j t hjt c b
  rcases row_price_or_vanish (hd j c) (z t) (fun a => u t a b) a₀
    (hdiff j t hjt c b) (hf t) (hu t b) with hpay|hzero
  · exact (h ⟨j,t,hjt,c,b,hpay⟩).elim
  · exact hzero a₀

end FormalDerivative.Szpiro.FieldProfile.Line
