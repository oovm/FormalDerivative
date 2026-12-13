import FormalDerivativeRiemann.DedekindIdealTheta
import FormalDerivativeRiemann.DedekindStripEndpoints

/-! The only remaining kernel input is a reciprocal-scale identity on t > 1.
All analytic conditions use the explicit sum over ideals. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex MeasureTheory Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K] {c : ℂ}

def thetaReciprocity (K : Type*) [Field K] [NumberField K] (c : ℂ) : Prop :=
  ∀ t : ℝ, 1 < t → idealTheta K (1/t) + c = (t : ℂ) * (idealTheta K t + c)

theorem thetaReciprocity.all_positive (h : thetaReciprocity K c) (t : ℝ) (ht : 0 < t) :
    idealTheta K (1/t) + c = (t : ℂ) * (idealTheta K t + c) := by
  rcases lt_trichotomy t 1 with hl | rfl | hr
  · have hx := h (1/t) ((one_lt_div ht).mpr hl)
    rw [one_div_one_div, ofReal_div, ofReal_one, one_div (t : ℂ)] at hx
    rw [hx, mul_inv_cancel_left₀ (ofReal_ne_zero.mpr ht.ne')]
  · simp
  · exact h t hr

noncomputable def thetaReciprocity.pair (h : thetaReciprocity K c) : WeakFEPair ℂ where
  f := fun t => idealTheta K t + c
  g := fun t => idealTheta K t + c
  k := 1
  ε := 1
  f₀ := c
  g₀ := c
  hf_int := (idealTheta_locallyIntegrable K).add (locallyIntegrableOn_const c)
  hg_int := (idealTheta_locallyIntegrable K).add (locallyIntegrableOn_const c)
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq := fun t ht => by simpa using h.all_positive t ht
  hf_top := fun r => by simpa using idealTheta_rapid K r
  hg_top := fun r => by simpa using idealTheta_rapid K r

theorem thetaReciprocity.self_dual (h : thetaReciprocity K c) : h.pair.symm = h.pair := by
  unfold WeakFEPair.symm pair
  congr 1 <;> simp

theorem thetaReciprocity.samples (h : thetaReciprocity K c) :
    matchesIdealSeries K h.pair (h.pair.k : ℂ)⁻¹ := by
  apply matches_of_archProfile
  intro t _
  change idealTheta K t + c - c = idealDilation K (archProfile K) (t ^ (1 : ℝ))
  rw [add_sub_cancel_right, Real.rpow_one]
  rfl

theorem thetaReciprocity.reflect (h : thetaReciprocity K c)
    {s : ℂ} (hs : 0 < s.re) (ht : s.re < 1) :
    completedZeta K (1-s) = completedZeta K s :=
  h.samples.reflect (inv_ne_zero (ofReal_ne_zero.mpr h.pair.hk.ne')) h.self_dual rfl hs ht

theorem thetaReciprocity.zero_iff (h : thetaReciprocity K c)
    {s : ℂ} (hs : 0 < s.re) (ht : s.re < 1) :
    continuedZeta K (1-s) = 0 ↔ continuedZeta K s = 0 :=
  h.samples.zero_iff (inv_ne_zero (ofReal_ne_zero.mpr h.pair.hk.ne')) h.self_dual rfl hs ht

theorem thetaReciprocity.strip_line (h : thetaReciprocity K c)
    (hc : sparseEndpointCapacity K) (hQ : sparseEndpointCapacity ℚ)
    {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hp : 0 < ρ.re) (ht : ρ.re < 1) : ρ.re = 1/2 := by
  by_contra hoff
  obtain ⟨_,_,_,hs,hl,hu⟩ := right_of_strip_zero (h.zero_iff hp ht) hz hp ht hoff
  exact no_right_zero_of_sparse_endpoint_capacity hc hQ hl hu hs

end FormalDerivativeRiemann.Dedekind
