module

public import FormalDerivativeElementary.ExponentialShiftDifference
import Mathlib.Tactic

public section

/-! A fixed finite collection of short translates detects a prescribed coefficient independently of all the other coefficients. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex
open scoped Classical

theorem expReadout_peak_insert (S : Finset ℂ) (z : ℂ) (hz : z ∉ S)
    {L : ℝ} (hL : 0 < L) :
    ∃ F : Finset ℝ, (∀ t ∈ F, t ∈ Set.Icc 0 L) ∧ ∃ k : ℝ, 0 < k ∧
      ∀ A : ℂ → ℂ, ∃ t ∈ F, k * ‖A z‖ ≤ ‖expReadout (insert z S) A t‖ := by
  induction S using Finset.induction_on generalizing L with
  | empty =>
    refine ⟨{0},by simpa using hL.le,1,one_pos,fun A => ⟨0,by simp,?_⟩⟩
    simp [expReadout]
  | @insert p S hp ih =>
    have hzp : z ≠ p := fun h => hz (mem_insert.mpr (.inl h))
    have hzs : z ∉ S := fun h => hz (mem_insert_of_mem h)
    have hps : p ∉ insert z S := by simp [hzp.symm,hp]
    obtain ⟨d,hd,hne⟩ := exp_separate_short hzp (half_pos hL)
    obtain ⟨F,hF,k,hk,hs⟩ := ih hzs (half_pos hL)
    let P := Complex.exp (p*d)
    let Z := Complex.exp (z*d) - P
    have hZ : 0 < ‖Z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let q := k * ‖Z‖ / (1 + ‖P‖)
    refine ⟨F ∪ F.image (fun t => t+d),?_,q,by unfold q; positivity,?_⟩
    · intro t ht
      rcases mem_union.mp ht with h | h
      · exact ⟨(hF t h).1,(hF t h).2.trans (half_le_self hL.le)⟩
      obtain ⟨s,hs',rfl⟩ := mem_image.mp h
      exact ⟨add_nonneg (hF s hs').1 hd.1,by linarith only [(hF s hs').2,hd.2]⟩
    intro A
    obtain ⟨t,ht,hval⟩ := hs (fun w => A w * (Complex.exp (w*d) - Complex.exp (p*d)))
    rw [expReadout_delete hps, norm_mul] at hval
    rw [Finset.insert_comm z p]
    let f := expReadout (insert p (insert z S)) A
    have hsum : k * (‖A z‖ * ‖Z‖) ≤ ‖f (t+d)‖ + ‖P‖ * ‖f t‖ := by
      rw [← norm_mul P (f t)]
      exact hval.trans (norm_sub_le _ _)
    by_cases ht' : q * ‖A z‖ ≤ ‖f t‖
    · exact ⟨t,mem_union_left _ ht,ht'⟩
    refine ⟨t+d,mem_union_right _ (mem_image_of_mem _ ht),?_⟩
    have he : (1+‖P‖) * (q * ‖A z‖) = k * (‖A z‖ * ‖Z‖) := by
      unfold q
      field_simp
    change q * ‖A z‖ ≤ ‖f (t+d)‖
    linarith only [hsum,he,mul_le_mul_of_nonneg_left (not_le.mp ht').le (norm_nonneg P)]

theorem expReadout_peak {S : Finset ℂ} {z : ℂ} (hz : z ∈ S) {L : ℝ} (hL : 0 < L) :
    ∃ F : Finset ℝ, (∀ t ∈ F, t ∈ Set.Icc 0 L) ∧ ∃ k : ℝ, 0 < k ∧
      ∀ A : ℂ → ℂ, ∃ t ∈ F, k * ‖A z‖ ≤ ‖expReadout S A t‖ := by
  simpa only [insert_erase hz] using
    expReadout_peak_insert (S.erase z) z (notMem_erase z S) hL

end FormalDerivativeElementary
