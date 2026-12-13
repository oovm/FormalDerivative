module

public import FormalDerivativeElementary.SpacedWindowGrid
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

public section

/-! Choose a subdivision before the scale; after deleting all marked intervals the surviving cardinality is still linear. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter
open scoped Classical

theorem spaced_grid_budget {κ L η B : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hη : 0 < η) (hB : 0 < B) :
    ∃ w C : ℝ, 0 < w ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ (a : ℝ) (M : Finset ℝ) (P : ℝ → Prop), (M.card:ℝ) ≤ B*T →
      (∀ y : ℝ, a ≤ y → y+L ≤ a+κ*T →
        ∃ x : ℝ, y ≤ x ∧ x+η ≤ y+L ∧ ∀ t ∈ Set.Icc x (x+η), P t) →
      ∃ U : Finset ℝ, T ≤ (U.card:ℝ) ∧ (U.card:ℝ) ≤ C*T ∧ spacedStarts U w ∧
        ∀ y ∈ U, a ≤ y ∧ y+w ≤ a+κ*T ∧ P y ∧ ∀ t ∈ Set.Icc y (y+w), t ∉ M := by
  let d := κ/(2*L)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt ((B+1)*2/d)
  have hj : 0 < (J:ℝ) := lt_trans (by positivity) hJ
  let w := η/(2*J)
  have hw : 0 < w := by unfold w; positivity
  have hw' : 2*w*J ≤ η := by unfold w; exact le_of_eq (by field_simp)
  refine ⟨w,d*J,hw,mul_pos hd hj,?_⟩
  filter_upwards [eventually_ge_atTop (2/d)] with T hT
  intro a M P hm hblocks
  have ht : 0 ≤ T := le_trans (by positivity) hT
  let N := ⌊d*T⌋₊
  have hn : (N:ℝ) ≤ d*T := Nat.floor_le (by positivity)
  have hn' : d*T/2 ≤ (N:ℝ) := by
    unfold N
    linarith only [Nat.lt_floor_add_one (d*T),(div_le_iff₀ hd).mp hT]
  have hspan : 2*L*N ≤ κ*T := by
    refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2*L)).trans_eq ?_
    unfold d
    field_simp
  have hgrid (i : ℕ) (hi : i ∈ range N) :
      ∃ x : ℝ, a+2*L*i ≤ x ∧ x+η ≤ a+2*L*i+L ∧ ∀ t ∈ Set.Icc x (x+η), P t := by
    have hnI : (i:ℝ)+1 ≤ N := by exact_mod_cast mem_range.mp hi
    apply hblocks _ (le_add_of_nonneg_right (by positivity))
    linarith only [hspan,mul_le_mul_of_nonneg_left hnI hL.le,hL]
  obtain ⟨S,hS,hs,hinside⟩ := spaced_block_grid hL hη
    (fun x => ∀ t ∈ Set.Icc x (x+η), P t) hgrid
  obtain ⟨V,hV,hv,hparent⟩ := spaced_subdivide hs hw hw'
  obtain ⟨U,hu,hcard,hclear⟩ := hv.clear M
  have hv' : (V.card:ℝ) = (N:ℝ)*J := by rw [hV,hS,Nat.cast_mul]
  refine ⟨U,?_,?_,hv.subset hu,?_⟩
  · have hc : (V.card:ℝ) ≤ U.card + (M.card:ℝ) := by exact_mod_cast hcard
    have hbound := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hd).mp hJ).le ht
    linarith only [hc,hv',hm,hbound,mul_le_mul_of_nonneg_right hn' hj.le]
  · have hc : (U.card:ℝ) ≤ (V.card:ℝ) := by exact_mod_cast card_le_card hu
    linarith only [hc,hv',mul_le_mul_of_nonneg_right hn hj.le]
  intro y hy
  obtain ⟨x,hx,hxy,hyx⟩ := hparent y (hu hy)
  obtain ⟨hx₁,hx₂,hP⟩ := hinside x hx
  exact ⟨hx₁.trans hxy,by linarith only [hyx,hx₂,hspan],
    hP y ⟨hxy,by linarith only [hw,hyx]⟩,hclear y hy⟩

end FormalDerivativeElementary
