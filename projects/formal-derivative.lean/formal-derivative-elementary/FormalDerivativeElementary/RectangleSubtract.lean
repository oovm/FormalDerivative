module

public import FormalDerivativeElementary.RectanglePrincipal
import Mathlib.Tactic

public section

/-! Subtract a principal part along the edges without fixing the value of either function at the pole. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex MeasureTheory Filter Topology
open scoped Real

theorem edge_integral_sub {a b : ℝ} {γ : ℝ → ℂ} (hc : Continuous γ)
    {f g : ℂ → ℂ} {p A : ℂ} (hn : ∀ t, γ t ≠ p)
    (hf : ∀ t ∈ Set.uIcc a b, AnalyticAt ℂ f (γ t))
    (he : ∀ z ≠ p, g z = f z - A/(z-p)) :
    (∫ t in a..b, g (γ t)) = (∫ t in a..b, f (γ t)) - (∫ t in a..b, A/(γ t-p)) := by
  have hi : ContinuousOn (fun t => f (γ t)) (Set.uIcc a b) :=
    fun t ht => ((hf t ht).continuousAt.comp hc.continuousAt).continuousWithinAt
  have hj : Continuous (fun t => A/(γ t-p)) :=
    continuous_const.div (hc.sub continuous_const) (fun t => sub_ne_zero.mpr (hn t))
  rw [← intervalIntegral.integral_sub hi.intervalIntegrable (hj.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun t _ => he _ (hn t)

theorem rectLoop_sub {l r d u : ℝ} {p A : ℂ}
    (hp : p ∈ Set.Ioo l r ×ℂ Set.Ioo d u) {f g : ℂ → ℂ}
    (hf : ∀ z ∈ Set.Icc l r ×ℂ Set.Icc d u,
      z.re = l ∨ z.re = r ∨ z.im = d ∨ z.im = u → AnalyticAt ℂ f z)
    (he : ∀ z ≠ p, g z = f z - A/(z-p)) :
    rectLoop l r d u g = rectLoop l r d u f - 2 * π * I * A := by
  have hx := (hp.1.1.trans hp.1.2).le
  have hy := (hp.2.1.trans hp.2.2).le
  have hor (y : ℝ) (hy' : y = d ∨ y = u) :
      (∫ t in l..r, g (verticalPoint t y)) = (∫ t in l..r, f (verticalPoint t y)) -
        (∫ t in l..r, A/(verticalPoint t y-p)) := by
    refine edge_integral_sub (γ := fun t => verticalPoint t y)
      (by unfold verticalPoint; fun_prop) ?_ ?_ he
    · intro t ht
      have h := congrArg Complex.im ht
      rw [verticalPoint_im] at h
      rcases hy' with rfl | rfl
      · exact hp.2.1.ne h
      · exact hp.2.2.ne' h
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    apply hf
    · rw [Complex.mem_reProdIm,verticalPoint_re,verticalPoint_im]
      exact ⟨ht,hy'.elim (fun h => h.symm ▸ Set.left_mem_Icc.mpr hy)
        (fun h => h.symm ▸ Set.right_mem_Icc.mpr hy)⟩
    · rw [verticalPoint_im]
      exact Or.inr (Or.inr hy')
  have vert (x : ℝ) (hx' : x = l ∨ x = r) :
      (∫ t in d..u, g (verticalPoint x t)) = (∫ t in d..u, f (verticalPoint x t)) -
        (∫ t in d..u, A/(verticalPoint x t-p)) := by
    refine edge_integral_sub (γ := verticalPoint x)
      (by unfold verticalPoint; fun_prop) ?_ ?_ he
    · intro t ht
      have h := congrArg Complex.re ht
      rw [verticalPoint_re] at h
      rcases hx' with rfl | rfl
      · exact hp.1.1.ne h
      · exact hp.1.2.ne' h
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    apply hf
    · rw [Complex.mem_reProdIm,verticalPoint_re,verticalPoint_im]
      exact ⟨hx'.elim (fun h => h.symm ▸ Set.left_mem_Icc.mpr hx)
        (fun h => h.symm ▸ Set.right_mem_Icc.mpr hx),ht⟩
    · rw [verticalPoint_re]
      exact hx'.imp_right Or.inl
  rw [← rectLoop_principal hp A,rectLoop,rectLoop,rectLoop,
    hor d (.inl rfl),hor u (.inr rfl),vert r (.inr rfl),vert l (.inl rfl)]
  ring

end FormalDerivativeElementary
