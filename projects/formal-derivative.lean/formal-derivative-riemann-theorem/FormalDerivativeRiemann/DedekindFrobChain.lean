import FormalDerivativeRiemann.DedekindFrobChoice

/-! One class contains unbounded actual primes and supports all the chains forced by the given zero. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

theorem frobBand_prime_above {P : ℚ[X]} {C : ConjClasses P.Gal} {c : ℝ}
    (h : bandRise (frobBand P C) c) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ inFrobClass P C p := by
  obtain ⟨n,l,r,hn,h₂,hl,hlr,_,hs⟩ := h 0 le_rfl (6*N)
  have hp : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hm := mul_le_mul_of_nonneg_left (Real.log_le_log hp (Nat.cast_le.mpr hlr))
    ((conjugacyMass_pos C).le)
  have hsub : Nat.primesLE l ⊆ Nat.primesLE r := by
    intro p h
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨h₁.trans hlr,h₂⟩
  rw [zero_mul,frobBand,frobBand,sub_sub_sub_comm,← sum_sdiff_eq_sub hsub] at hs
  by_contra! hf
  have he (p : ℕ) (h : p ∈ Nat.primesLE r \ Nat.primesLE l) :
      ¬ inFrobClass P C p := by
    have hpr := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
    have hpl : l < p := lt_of_not_ge fun he =>
      (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨he,hpr⟩)
    exact hf p hpr (by omega)
  rw [sum_eq_zero (fun p hp' => by simp [he p hp'])] at hs
  linarith only [hs,hm]

theorem frobBand_chain_of_zero (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlo : 1/2 < ρ.re) (hlt : ρ.re < 1) :
    ∃ C : ConjClasses (minpoly ℚ (θ:K)).Gal, 0 < conjugacyMass C ∧
      (∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ inFrobClass (minpoly ℚ (θ:K)) C p) ∧
      ∀ a b c : ℝ, 1/2 < a → a < b → b < c → c < ρ.re →
        bandChain (frobBand (minpoly ℚ (θ:K)) C) a b c := by
  obtain ⟨C,hC⟩ := frobBand_choice θ he hd hz hlo hlt
  obtain ⟨c,hl,hc⟩ := exists_between hlo
  exact ⟨C,conjugacyMass_pos C,frobBand_prime_above (hC c hl hc),
    fun _ _ _ ha hab hbc hr => hC.chain (frobBand_growth _ C) ha hab hbc hr⟩

end FormalDerivativeRiemann.Dedekind
