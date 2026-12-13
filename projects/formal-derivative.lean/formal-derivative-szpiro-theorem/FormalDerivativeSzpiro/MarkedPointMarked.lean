import FormalDerivativeSzpiro.MarkedPointGrowth
import FormalDerivativeSzpiro.MarkedBoxedList

/-! Specialize the two branches to the same boxed representatives.
The scale, the degree, and the allowed node growth are independent
of the later reduction prime. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial NumberField Height
open scoped Classical WithZero

variable {K I A B S V : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I]
variable [Fintype A] [Fintype V] [Fintype B] [DecidableEq B] {n d m H T : ℕ}

theorem point_marked_fork (ι : S → V) {C₀ F ρ l δ Λ : ℝ} {W : Set K}
    (hT : 0 < T) (hbud : pointBudget (Fintype.card V) H T d m C₀ ρ l)
    (hH : 0 < H) (hn : Fintype.card I * H ^ Fintype.card V < n * Fintype.card B)
    (hF : Real.log (Fintype.card I) ≤ F*T)
    {w : Fin n → K} {x y : Fin n → 𝓞 K}
    (hw : ∀ t, badPoint δ (pointReserve K (Fintype.card V) C₀ F) W (w t))
    (hb : ∀ t, boxedPair (w t) (x t) (y t))
    (hgap : ∀ j t, j < t → Λ * markedHeight (w j) < δ/2 * markedHeight (w t))
    (z : Fin n → V → 𝓞 K) (u : Fin n → A → B → I → 𝓞 K) (a₀ : A)
    (E : Fin n → ℝ) (hE : ∀ t, 0 ≤ E t)
    (hz : ∀ t (v : InfinitePlace K) i, v (z t i : K) ≤ Real.exp (E t))
    (hsmall : ∀ t, totalWeight K * C₀ * E t ≤ δ/2 * markedHeight (w t))
    (hu : ∀ t b (v : AbsoluteValue K ℝ), ∃ a, ∀ i, v (u t a b i : K) ≤
      Real.exp (lowerLog ((x t : K)^T) ((y t : K)^T) v)) :
    let Z := fun j i => (z j i : K)
    let U := fun j a b i => (u j a b i : K)
    ((∃ P, pointForward d (m+1) Z U a₀ P) ∧
      ∀ P, pointForward d (m+1) Z U a₀ P →
        ∃ j t, j < t ∧ ∃ c b, ∃ k : V →₀ ℕ, k.degree < m+1 ∧ ∃ r : K, r ≠ 0 ∧
          (∀ a, (pointTranslate (Z t) (∑ i, C (U t a b i) * P j c i)).coeff k = r) ∧
          Λ * (T * markedHeight (w j)) < logHeight (pointTable (d+1) (P j c))) ∨
    pointForwardHit ι d m z u a₀ := by
  let f := fun t => lowerLog ((x t : K)^T) ((y t : K)^T)
  have save (t : Fin n) := boxed_saving (hw t) (hb t) hT
  have hs (t : Fin n) : T * pointReserve K (Fintype.card V) C₀ F +
      δ * (T * markedHeight (w t)) ≤ -placeSum (f t) := by
    have hJ : 0 ≤ joint (w t) := by
      unfold joint
      exact finsum_nonneg fun p => by split <;> first | exact le_refl _ | exact weight_nonneg p
    unfold f
    linarith only [(save t).2,mul_nonneg (Nat.cast_nonneg T : (0:ℝ) ≤ T) hJ]
  rcases point_priced_fork ι hbud hH hn z u a₀ E hE hz f (fun t => (save t).1) hu
      with ⟨hsol,hprice⟩|h
  · refine Or.inl ⟨hsol,?_⟩
    intro P hP
    obtain ⟨j,t,hjt,c,b,k,hk,r,hr,he,hcoeff⟩ := point_paid_growth (hprice P hP)
      hbud.1 hF hE hsmall hs
    refine ⟨j,t,hjt,c,b,k,hk,r,hr,he,?_⟩
    have hg := mul_lt_mul_of_pos_left (hgap j t hjt) (by exact_mod_cast hT : (0:ℝ) < T)
    linarith only [hg,hcoeff]
  · exact Or.inr h

end FormalDerivative.Szpiro.FieldProfile.Line
