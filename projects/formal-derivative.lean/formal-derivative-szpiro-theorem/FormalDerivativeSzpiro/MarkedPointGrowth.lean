import FormalDerivativeSzpiro.MarkedPointPricedFork
import FormalDerivativeSzpiro.MarkedPointSize

/-! The node may grow with the marked height. Keep the variable part
of its cost separate from the fixed table allowance. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial NumberField Height
open scoped Classical WithZero

variable {K I A B V : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I]
variable [Fintype V] {n d m T : ℕ} {C₀ F δ : ℝ}

noncomputable def pointReserve (K : Type*) [Field K] [NumberField K] (r : ℕ) (C₀ F : ℝ) : ℝ :=
  totalWeight K * (C₀ * Real.log 2 + (F + r * C₀))

theorem point_paid_growth {z : Fin n → V → K} {u : Fin n → A → B → I → K}
    {P : Fin n → B → I → MvPolynomial V K} {f : Fin n → AbsoluteValue K ℝ → ℝ}
    {E h : Fin n → ℝ} (hp : pointPaid d m z u f E P)
    (hd : (d:ℝ) ≤ C₀*T) (hF : Real.log (Fintype.card I) ≤ F*T)
    (hE : ∀ t, 0 ≤ E t)
    (hsmall : ∀ t, totalWeight K * C₀ * E t ≤ δ/2 * h t)
    (hs : ∀ t, T * pointReserve K (Fintype.card V) C₀ F + δ * (T * h t) ≤ -placeSum (f t)) :
    ∃ j t, j < t ∧ ∃ c b, ∃ k : V →₀ ℕ, k.degree < m ∧ ∃ w : K, w ≠ 0 ∧
      (∀ a, (pointTranslate (z t) (∑ i, C (u t a b i) * P j c i)).coeff k = w) ∧
      δ/2 * (T * h t) ≤ logHeight (pointTable (d+1) (P j c)) := by
  obtain ⟨j,t,hjt,c,b,k,hk,w,hw,he,hprice⟩ := hp
  refine ⟨j,t,hjt,c,b,k,hk,w,hw,he,?_⟩
  have hτ : (0:ℝ) ≤ totalWeight K := Nat.cast_nonneg _
  have hlog := mul_le_mul_of_nonneg_left
    (point_table_log V (Fintype.card_pos (α := I)) hd hF) hτ
  have hcost := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd
    (add_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (hE t))) hτ
  have hnode := mul_le_mul_of_nonneg_left (hsmall t) (Nat.cast_nonneg T)
  have hsave := hs t
  unfold pointReserve at hsave
  linarith only [hsave,hprice,hlog,hcost,hnode]

end FormalDerivative.Szpiro.FieldProfile.Line
