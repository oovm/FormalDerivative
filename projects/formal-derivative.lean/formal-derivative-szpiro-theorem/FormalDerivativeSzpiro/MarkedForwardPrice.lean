import FormalDerivativeSzpiro.MarkedForwardRows
import FormalDerivativeSzpiro.MarkedBoxedList

/-! Charge a strictly later marked point to a nonzero reading of an
earlier row. The price holds for every simultaneous choice of rows. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Height
open scoped Classical WithZero

variable {K I B A : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I]
variable [Fintype B] [DecidableEq B] {n m d T : ℕ} {δ H : ℝ} {S : Set K}
variable {w : Fin n → K} {x y : Fin n → 𝓞 K}

def forwardPrice (d m T : ℕ) (δ H : ℝ) (w z : Fin n → K)
    (u : Fin n → A → B → I → K) (a₀ : A) (P : Fin n → B → I → K[X]) : Prop :=
  ∃ j t, j < t ∧ ∃ c b, ∃ k < m,
    (∑ i, u t a₀ b i * eval (z t) (hasseDeriv k (P j c i))) ≠ 0 ∧
    T * (joint (w t) + H) + δ * (T * markedHeight (w t)) <
      logHeight (rowCoeffs d (P j c)) + logHeight (rowTest d k (z t)) +
        (totalWeight K : ℝ) * Real.log (Fintype.card I * ((d:ℝ)+1))

theorem forward_marked_price (hm : 0 < m)
    (hn : Fintype.card I * (d+m) < n * (m * Fintype.card B))
    (hT : 0 < T) (hw : ∀ j, badPoint δ H S (w j)) (hb : ∀ j, boxedPair (w j) (x j) (y j))
    {z : Fin n → K} {u : Fin n → A → B → I → K} {a₀ : A}
    (hu : ∀ j b (v : AbsoluteValue K ℝ), ∃ a, ∀ i, v (u j a b i) ≤
      Real.exp (lowerLog ((x j : K)^T) ((y j : K)^T) v))
    {P : Fin n → B → I → K[X]} (hP : forwardRows d m z u a₀ P) :
    forwardPrice d m T δ H w z u a₀ P := by
  have saving (j : Fin n) := boxed_saving (hw j) (hb j) hT
  obtain ⟨j,t,hjt,c,b,k,hk,he,hprice⟩ := row_later_price hm hn z u a₀ P
    hP.1 hP.2.1 hP.2.2 (fun j => lowerLog ((x j : K)^T) ((y j : K)^T))
    (fun j => (saving j).1) hu
  exact ⟨j,t,hjt,c,b,k,hk,he,lt_of_lt_of_le (by linarith only [(saving t).2]) hprice⟩

theorem forward_marked_fork [Fintype A] (V : Type*) (hm : 0 < m)
    (hn : Fintype.card I * (d+m) < n * (m * Fintype.card B))
    (hT : 0 < T) (hw : ∀ j, badPoint δ H S (w j)) (hb : ∀ j, boxedPair (w j) (x j) (y j))
    {z : Fin n → 𝓞 K} (hz : Function.Injective z) (u : Fin n → A → B → I → 𝓞 K) (a₀ : A)
    (hu : ∀ j b (v : AbsoluteValue K ℝ), ∃ a, ∀ i, v (u j a b i : K) ≤
      Real.exp (lowerLog ((x j : K)^T) ((y j : K)^T) v)) :
    let Z := fun j => (z j : K)
    let U := fun j a b i => (u j a b i : K)
    ((∃ P, forwardRows d m Z U a₀ P) ∧
      ∀ P, forwardRows d m Z U a₀ P → forwardPrice d m T δ H w Z U a₀ P) ∨
      forwardHit V d m z u a₀ := by
  rcases forward_rows_or_hit V d m hz u a₀ with h|h
  · exact Or.inl ⟨h,fun _ hP => forward_marked_price hm hn hT hw hb hu hP⟩
  · exact Or.inr h

end FormalDerivative.Szpiro.FieldProfile.Line
