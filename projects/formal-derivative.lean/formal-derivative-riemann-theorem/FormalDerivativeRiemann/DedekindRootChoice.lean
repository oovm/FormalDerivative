import FormalDerivativeRiemann.DedekindRootReconstruction

/-! Choose one exact multiplicity before choosing any exponent or scale. A zero coefficient cannot carry the excess. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

variable (K : Type*) [Field K] [NumberField K]

theorem rootBand_choice {P : ℚ[X]} (hi : Irreducible P)
    (hd : P.natDegree = Module.finrank ℚ K) {ρ : ℂ}
    (hz : continuedZeta K ρ = 0) (hlo : 1/2 < ρ.re) (hlt : ρ.re < 1) :
    ∃ k : ℕ, k ≤ Module.finrank ℚ K ∧ bandRisesBelow (rootBand K P k) ρ.re := by
  rcases band_fixed_side K hz hlt with h|h
  · rw [rootBand_field K hi hd] at h
    obtain ⟨k,hk,hr⟩ := bandRisesBelow.sum_choice hlo h
    exact ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),
      (bandRisesBelow.unscale (F := rootBand K P k) hlo (Nat.cast_nonneg k) hr).2⟩
  · rw [rootBand_complement K hi hd] at h
    obtain ⟨k,hk,hr⟩ := bandRisesBelow.sum_choice hlo h
    have hkd := Nat.le_of_lt_succ (mem_range.mp hk)
    have ht : 0 ≤ (Module.finrank ℚ K:ℝ)-k := sub_nonneg.mpr (Nat.cast_le.mpr hkd)
    exact ⟨k,hkd,(bandRisesBelow.unscale (F := rootBand K P k) hlo ht hr).2⟩

theorem rootBand_chain_of_zero {ρ : ℂ}
    (hz : continuedZeta K ρ = 0) (hlo : 1/2 < ρ.re) (hlt : ρ.re < 1) :
    ∃ θ : 𝓞 K, 0 < θ.exponent ∧ (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K ∧
      ∃ k : ℕ, k ≤ Module.finrank ℚ K ∧
        ∀ a b c : ℝ, 1/2 < a → a < b → b < c → c < ρ.re →
          bandChain (rootBand K (minpoly ℚ (θ:K)) k) a b c := by
  obtain ⟨θ,he,hi,hd⟩ := exists_root_model K
  obtain ⟨k,hk,hr⟩ := rootBand_choice K hi hd hz hlo hlt
  exact ⟨θ,he,hd,k,hk,fun _ _ _ ha hab hbc hc =>
    hr.chain (rootBand_growth K _ k) ha hab hbc hc⟩

end FormalDerivativeRiemann.Dedekind
