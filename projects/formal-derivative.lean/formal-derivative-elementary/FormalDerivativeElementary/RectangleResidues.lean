module

public import FormalDerivativeElementary.RectangleSubtract
public import FormalDerivativeElementary.RemoveSimplePart
import Mathlib.Tactic

public section

/-! A finite set of punctured residue limits suffices for the oriented rectangle identity. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex MeasureTheory Filter Topology
open scoped Real

open scoped Classical

theorem rectLoop_residues {l r d u : ℝ} (hx : l ≤ r) (hy : d ≤ u)
    (s : Finset ℂ) (A : ℂ → ℂ) {f : ℂ → ℂ}
    (hi : ∀ p ∈ s, p ∈ Set.Ioo l r ×ℂ Set.Ioo d u)
    (ha : ∀ z ∈ Set.Icc l r ×ℂ Set.Icc d u, z ∉ s → AnalyticAt ℂ f z)
    (hr : ∀ p ∈ s, Tendsto (fun z => (z-p)*f z) (𝓝[≠] p) (𝓝 (A p))) :
    rectLoop l r d u f = 2 * π * I * ∑ p ∈ s, A p := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [rectLoop_zero hx hy (fun z hz => ha z hz (by simp))]
  | @insert p s hp ih =>
    have hpi := hi p (mem_insert_self _ _)
    have hn : ∀ᶠ z in 𝓝[≠] p, AnalyticAt ℂ f z := by
      have ho := (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hpi
      have hc := s.finite_toSet.isClosed.isOpen_compl.mem_nhds (show p ∈ (s : Set ℂ)ᶜ from hp)
      filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds ho,
        eventually_nhdsWithin_of_eventually_nhds hc] with z hz hzo hzc
      exact ha z ⟨Set.Ioo_subset_Icc_self hzo.1,Set.Ioo_subset_Icc_self hzo.2⟩
        (fun h => hzc ((mem_insert.mp h).resolve_left hz))
    obtain ⟨g,hg,he⟩ := removeSimplePart hn (hr p (mem_insert_self _ _))
    have ha' : ∀ z ∈ Set.Icc l r ×ℂ Set.Icc d u, z ∉ s → AnalyticAt ℂ g z := by
      intro z hz hzs
      by_cases hzp : z = p
      · exact hzp.symm ▸ hg
      have hf := ha z hz (by simp [hzp,hzs])
      have ht : AnalyticAt ℂ (fun w => f w - A p/(w-p)) z :=
        hf.sub (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hzp))
      exact ht.congr (eventually_of_mem (isOpen_ne.mem_nhds hzp) fun w hw => (he w hw).symm)
    have hr' : ∀ q ∈ s, Tendsto (fun z => (z-q)*g z) (𝓝[≠] q) (𝓝 (A q)) := by
      intro q hq
      exact otherSimplePart_limit (p := p) (fun h => hp (h ▸ hq)) he (hr q (mem_insert_of_mem hq))
    have hb : ∀ z ∈ Set.Icc l r ×ℂ Set.Icc d u,
        z.re = l ∨ z.re = r ∨ z.im = d ∨ z.im = u → AnalyticAt ℂ f z := by
      intro z hz heq
      apply ha z hz
      intro h
      have h' := hi z h
      exact heq.elim h'.1.1.ne' (fun h₁ => h₁.elim h'.1.2.ne
        (fun h₂ => h₂.elim h'.2.1.ne' h'.2.2.ne))
    have hind := ih (fun q hq => hi q (mem_insert_of_mem hq)) ha' hr'
    rw [rectLoop_sub hpi hb he] at hind
    rw [sum_insert hp,mul_add,add_comm]
    exact sub_eq_iff_eq_add.mp hind

end FormalDerivativeElementary
