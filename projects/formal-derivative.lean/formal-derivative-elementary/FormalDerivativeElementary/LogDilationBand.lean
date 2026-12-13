module

public import FormalDerivativeElementary.SpacedIntervalSelection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

public section

/-! Reflection from separated center intervals to separated multiplicative dilations. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- The starts and width are in logarithmic coordinates; the argument is a positive scale. -/
@[expose] def inLogBand (S : Finset ℝ) (w s : ℝ) : Prop :=
  ∃ x ∈ S, s ∈ Set.Icc (Real.exp x) (Real.exp (x+w))

theorem reflect_log_band (S : Finset ℝ) {w T L : ℝ} (hs : spacedStarts S w)
    (h : ∀ x ∈ S, T-L ≤ x ∧ x+w ≤ T) :
    ∃ U : Finset ℝ, U.card = S.card ∧ spacedStarts U w ∧
      (∀ u ∈ U, 0 ≤ u ∧ u+w ≤ L) ∧
      ∀ s : ℝ, inLogBand U w s → ∃ x ∈ S, T-Real.log s ∈ Set.Icc x (x+w) := by
  let f := fun x : ℝ => T-(x+w)
  have hf : Function.Injective f := by
    intro x y hxy
    unfold f at hxy
    linarith
  refine ⟨S.image f,card_image_of_injective _ hf,?_,?_,?_⟩
  · intro u hu v hv huv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    unfold f at huv ⊢
    linarith only [hs y hy x hx (by linarith only [huv])]
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    unfold f
    constructor <;> linarith only [(h x hx).1,(h x hx).2]
  · rintro s ⟨u,hu,hl,hr⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    have hp := (Real.exp_pos _).trans_le hl
    have ha := (Real.le_log_iff_exp_le hp).mpr hl
    have hb := (Real.log_le_iff_le_exp hp).mpr hr
    unfold f at ha hb
    exact ⟨x,hx,by constructor <;> linarith only [ha,hb]⟩

theorem inLogBand.bounds {S : Finset ℝ} {B w s : ℝ} (hB : 0 < B)
    (h : ∀ u ∈ S, 0 ≤ u ∧ u+w ≤ Real.log B) (hs : inLogBand S w s) :
    s ∈ Set.Icc 1 B := by
  obtain ⟨x,hx,hl,hr⟩ := hs
  exact ⟨(Real.one_le_exp (h x hx).1).trans hl,
    hr.trans ((Real.le_log_iff_exp_le hB).mp (h x hx).2)⟩

end FormalDerivativeElementary
