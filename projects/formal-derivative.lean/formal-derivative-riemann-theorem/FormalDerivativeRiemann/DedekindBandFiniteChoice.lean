import FormalDerivativeRiemann.DedekindBandFixedSide

/-! Failure below a fixed exponent is closed under addition and nonnegative scaling. Select one summand before all exponents. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem bandRise_add {F G : ℕ → ℝ} {a : ℝ} (h : bandRise (F+G) a) :
    bandRise F a ∨ bandRise G a := by
  by_contra! hf
  obtain ⟨hf,hg⟩ := hf
  unfold bandRise at hf hg
  push Not at hf hg
  obtain ⟨C,hC,N,hN⟩ := hf
  obtain ⟨D,hD,M,hM⟩ := hg
  obtain ⟨n,l,r,hn,h₂,hl,hlr,hr,hs⟩ := h (C+D) (by positivity) (max N M)
  rw [Pi.add_apply,Pi.add_apply] at hs
  linarith only [hs,hN n l r (le_trans (le_max_left _ _) hn) h₂ hl hlr hr,
    hM n l r (le_trans (le_max_right _ _) hn) h₂ hl hlr hr]

theorem bandRisesBelow.add_choice {F G : ℕ → ℝ} {β : ℝ} (h : bandRisesBelow (F+G) β) :
    bandRisesBelow F β ∨ bandRisesBelow G β := by
  by_cases hf : bandRisesBelow F β
  · exact Or.inl hf
  unfold bandRisesBelow at hf
  push Not at hf
  obtain ⟨b,hb,hb',hf⟩ := hf
  right
  intro c _ hc
  rcases bandRise_add (h (max b c) (hb.trans_le (le_max_left _ _)) (max_lt hb' hc)) with hr|hr
  · exact False.elim (hf (hr.mono (le_max_left _ _)))
  · exact hr.mono (le_max_right _ _)

theorem bandRisesBelow.sum_choice {ι : Type*} {s : Finset ι} {F : ι → ℕ → ℝ}
    {β : ℝ} (hb : 1/2 < β) (h : bandRisesBelow (∑ i ∈ s, F i) β) :
    ∃ i ∈ s, bandRisesBelow (F i) β := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨b,hl,hr⟩ := exists_between hb
    obtain ⟨n,l,r,_,_,_,_,_,hs⟩ := h b hl hr 0 le_rfl 0
    simp at hs
  | @insert i s hi ih =>
    rw [sum_insert hi] at h
    rcases h.add_choice with hf|hg
    · exact ⟨i,mem_insert_self _ _,hf⟩
    obtain ⟨j,hj,hh⟩ := ih hg
    exact ⟨j,mem_insert_of_mem hj,hh⟩

theorem bandRisesBelow.unscale {F : ℕ → ℝ} {β t : ℝ} (hb : 1/2 < β) (ht : 0 ≤ t)
    (h : bandRisesBelow (fun n => t * F n) β) : 0 < t ∧ bandRisesBelow F β := by
  have hp : 0 < t := by
    obtain ⟨b,hl,hr⟩ := exists_between hb
    obtain ⟨n,l,r,_,_,_,_,_,hs⟩ := h b hl hr 0 le_rfl 0
    exact lt_of_le_of_ne ht (fun he => by simp [← he] at hs)
  refine ⟨hp,fun b hl hr C hC N => ?_⟩
  obtain ⟨n,l,r,hn,h₂,hi,hij,hj,hs⟩ := h b hl hr (t*C) (by positivity) N
  rw [mul_assoc,← mul_sub] at hs
  exact ⟨n,l,r,hn,h₂,hi,hij,hj,lt_of_mul_lt_mul_left hs hp.le⟩

end FormalDerivativeRiemann.Dedekind
