module

public import FormalDerivativeElementary.FiniteEndpointTests
public import FormalDerivativeElementary.SimultaneousCellRounding
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

public section

/-! Uniform rounding over arbitrary real test sets via exact closed-interval endpoints. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- Each cell and lift scores a weighted sum of closed interval indicators. -/
@[expose] noncomputable def closedCellScore {α κ ν : Type*} (P : Finset ν)
    (ω : ν → ℝ) (L R : κ → α → ν → ℝ) (i : κ) (x : ℝ) (a : α) : ℝ :=
  ∑ u ∈ P, if x ∈ Set.Icc (L i a u) (R i a u) then ω u else 0

theorem round_closed_cells {α κ ν : Type*} (A : Finset α) (I : Finset κ) (P : Finset ν)
    (H : Set ℝ) (p : κ → α → ℝ) (ω : ν → ℝ) (L R : κ → α → ν → ℝ)
    {t D b δ : ℝ} (hA : A.Nonempty) (ht : 0 < t)
    (hp : ∀ i ∈ I, ∀ a ∈ A, 0 ≤ p i a) (hm : ∀ i ∈ I, ∑ a ∈ A, p i a ≤ 1)
    (hx : ∀ i ∈ I, ∀ x ∈ H, ∀ a ∈ A, closedCellScore P ω L R i x a ∈ Set.Icc (0:ℝ) D)
    (hgap : ∀ x ∈ H, b + δ ≤ (1-t*D) *
      ∑ i ∈ I, ∑ a ∈ A, p i a * closedCellScore P ω L R i x a)
    (hsize : ((4 * (I.card * (A.card * P.card)) + 1 : ℕ) : ℝ) < Real.exp (t*δ)) :
    ∃ f : κ → α, (∀ i, f i ∈ A) ∧ ∀ x ∈ H, b < ∑ i ∈ I, closedCellScore P ω L R i x (f i) := by
  let T := I ×ˢ (A ×ˢ P)
  let ends := fun (F : κ → α → ν → ℝ) => T.image fun z => F z.1 z.2.1 z.2.2
  let E := ends L ∪ ends R
  have he (F : κ → α → ν → ℝ) : (ends F).card ≤ I.card * (A.card * P.card) := by
    simpa only [T,card_product] using
      (card_image_le (s := T) (f := fun z => F z.1 z.2.1 z.2.2))
  obtain ⟨S,hs,hsub,hrep⟩ := endpoint_representatives E H
  have hcard : (S.card:ℝ) < Real.exp (t*δ) := by
    have hE : E.card ≤ (ends L).card + (ends R).card := card_union_le _ _
    have hc : S.card ≤ 4 * (I.card * (A.card * P.card)) + 1 := by
      have := he L
      have := he R
      omega
    exact (Nat.cast_le.mpr hc).trans_lt hsize
  obtain ⟨f,hf,hwin⟩ := round_cell_scores_of_margin A S I p (closedCellScore P ω L R)
    hA ht hp hm (fun i hi y hy => hx i hi y (hsub y hy))
    (fun y hy => hgap y (hsub y hy)) hcard
  refine ⟨f,hf,?_⟩
  intro x hx'
  obtain ⟨y,hy,hxy⟩ := hrep x hx'
  refine (hwin y hy).trans_eq (sum_congr rfl fun i hi => ?_)
  unfold closedCellScore
  refine sum_congr rfl fun u hu => ?_
  have hz : (i,f i,u) ∈ T := mem_product.mpr ⟨hi,mem_product.mpr ⟨hf i,hu⟩⟩
  have hl : L i (f i) u ∈ E := mem_union_left _ (mem_image_of_mem
    (fun z => L z.1 z.2.1 z.2.2) hz)
  have hr : R i (f i) u ∈ E := mem_union_right _ (mem_image_of_mem
    (fun z => R z.1 z.2.1 z.2.2) hz)
  simp only [Set.mem_Icc,(hxy _ hl).1,(hxy _ hr).2]

end FormalDerivativeElementary
