import FormalDerivativeRiemann.DedekindBandChain

/-! Fix one side before choosing any exponent below the zero, then retain that side for every window chain. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem bandRise.mono {F : ℕ → ℝ} {a b : ℝ} (h : bandRise F b) (hab : a ≤ b) :
    bandRise F a := by
  intro C hC N
  obtain ⟨n,l,r,hN,hn,hl,hlr,hr,hs⟩ := h C hC N
  refine ⟨n,l,r,hN,hn,hl,hlr,hr,lt_of_le_of_lt ?_ hs⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ n by omega)) (sub_le_sub_right hab 1)) hC

def bandRisesBelow (F : ℕ → ℝ) (β : ℝ) : Prop :=
  ∀ c : ℝ, 1/2 < c → c < β → bandRise F c

theorem bandRisesBelow.chain {F : ℕ → ℝ} {d : ℕ} {β : ℝ}
    (h : bandRisesBelow F β) (hg : bandGrowth F d) {a b c : ℝ}
    (ha : 1/2 < a) (hab : a < b) (hbc : b < c) (hc : c < β) :
    bandChain F a b c :=
  (h c ((ha.trans hab).trans hbc) hc).chain hg (by linarith) hab

variable (K : Type*) [Field K] [NumberField K]

theorem band_fixed_side {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1) :
    bandRisesBelow (primeBandError K) ρ.re ∨ bandRisesBelow (complementBand K) ρ.re := by
  by_cases h : bandRisesBelow (primeBandError K) ρ.re
  · exact Or.inl h
  unfold bandRisesBelow at h
  push Not at h
  obtain ⟨b,hb,hb',hf⟩ := h
  right
  intro c _ hc
  rcases bandSurplus_dichotomy K hz hlt (hb.trans_le (le_max_left b c))
      (max_lt hb' hc) with h|h
  · exact False.elim (hf (h.rise.mono (le_max_left _ _)))
  · exact h.rise.mono (le_max_right _ _)

theorem band_chain_of_zero {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1) :
    ∃ F : ℕ → ℝ, (F = primeBandError K ∨ F = complementBand K) ∧
      ∀ a b c : ℝ, 1/2 < a → a < b → b < c → c < ρ.re → bandChain F a b c := by
  rcases band_fixed_side K hz hlt with h|h
  · exact ⟨_,Or.inl rfl,fun _ _ _ ha hab hbc hc =>
      h.chain (primeBand_growth K) ha hab hbc hc⟩
  · exact ⟨_,Or.inr rfl,fun _ _ _ ha hab hbc hc =>
      h.chain (complementBand_growth K) ha hab hbc hc⟩

end FormalDerivativeRiemann.Dedekind
