import FormalDerivativeCollatz.CoupledSpectrumSum

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- One realized arrival derivative at the even side of an odd fork.
Equal clocks count once, independently of the number of witnesses. -/
def ForkSpectrum (u : ℕ) : Set (ℕ × ℕ) :=
  {c | ∃ v : ℕ, 0 < v ∧ shortcut^[c.1] v = 3*u+1 ∧ oddSteps c.1 v = c.2}

noncomputable def clockGain (c : ℕ × ℕ) : ℝ :=
  (c.2:ℝ) * log 3 - (c.1:ℝ) * log 2

theorem ForkSpectrum.source_bound {u : ℕ} {c : ℕ × ℕ} (h : c ∈ ForkSpectrum u) :
    ∃ v : ℕ, 0 < v ∧ shortcut^[c.1] v = 3*u+1 ∧ oddSteps c.1 v = c.2 ∧
      clockGain c - log (3*u+1 : ℕ) ≤ -log v := by
  obtain ⟨v, hv, he, ho⟩ := h
  refine ⟨v, hv, he, ho, ?_⟩
  have hl := (pathError_between hv c.1).1
  unfold pathError at hl
  rw [he, ho] at hl
  unfold clockGain
  linarith

theorem ForkSpectrum.unique {u y : ℕ} {c d : ℕ × ℕ}
    (hc : c ∈ ForkSpectrum u) (hd : d ∈ ForkSpectrum y)
    (he : clockGain c = clockGain d) : c = d := by
  obtain ⟨v, _, _, hv⟩ := hc
  obtain ⟨w, _, _, hw⟩ := hd
  have h : gain v c.1 = gain w d.1 := by
    simp only [gain, hv, hw]
    exact he
  obtain ⟨ht, ho⟩ := gain_eq_clocks h
  exact Prod.ext ht (hv.symm.trans (ho.trans hw))

/-- The union of all realized spectra, retaining a label for the fork. -/
abbrev SpectrumIndex {ι : Type*} (u : ι → ℕ) :=
  {p : ι × ℕ × ℕ // u p.1 % 2 = 1 ∧ p.2 ∈ ForkSpectrum (u p.1)}

theorem spectrum_witness {ι : Type*} {S : Set ℕ} (hs : ForwardSpine S)
    {u : ι → ℕ} (hm : ∀ i, u i ∈ S) (p : SpectrumIndex u) :
    ∃ v : ℕ, 0 < v ∧ FirstEntry S v (p.val.2.1+1) (shortcut (u p.val.1)) ∧
      oddSteps (p.val.2.1+1) v = p.val.2.2 ∧
      clockGain p.val.2 - log (3*u p.val.1+1 : ℕ) ≤ -log v := by
  obtain ⟨v, hv, he, ho, hl⟩ := ForkSpectrum.source_bound p.property.2
  obtain ⟨hw, ht⟩ := hs.odd_side (hm p.val.1) p.property.1
  refine ⟨v, hv, hs.first hw he ht (hs.step (hm _)), ?_, hl⟩
  rw [oddSteps_succ, he, ho]
  have := p.property.1
  omega

end FormalDerivativeCollatz.Coupling
