import FormalDerivativeRiemann.DedekindRootBandPolynomial

/-! The selected class contains arbitrarily large actual primes. The primitive integer may be fixed before choosing a zero. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

variable {K : Type*} [Field K] [NumberField K]

theorem rootBand_prime_above {P : ℚ[X]} {k : ℕ} {c : ℝ}
    (h : bandRise (rootBand K P k) c) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ linearMultiplicity K p = k := by
  obtain ⟨n,l,r,hn,h₂,hl,hlr,_,hs⟩ := h 0 le_rfl (6*N)
  have hp : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hm := mul_le_mul_of_nonneg_left (Real.log_le_log hp (Nat.cast_le.mpr hlr))
    (galoisRootShare_nonneg P k)
  have hsub : Nat.primesLE l ⊆ Nat.primesLE r := by
    intro p h
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨h₁.trans hlr,h₂⟩
  rw [zero_mul,rootBand,rootBand,sub_sub_sub_comm,← sum_sdiff_eq_sub hsub] at hs
  by_contra! hf
  have he (p : ℕ) (h : p ∈ Nat.primesLE r \ Nat.primesLE l) :
      linearMultiplicity K p ≠ k := by
    have hpr := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
    have hpl : l < p := lt_of_not_ge fun he =>
      (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨he,hpr⟩)
    exact hf p hpr (by omega)
  rw [sum_eq_zero (fun p hp' => by simp [he p hp'])] at hs
  linarith only [hs,hm]

theorem polynomialRootBand_of_zero (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlo : 1/2 < ρ.re) (hlt : ρ.re < 1) :
    ∃ k : ℕ, k ≤ Module.finrank ℚ K ∧
      (∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ residueRootCount (minpoly ℤ θ) p = k) ∧
      ∀ a b c : ℝ, 1/2 < a → a < b → b < c → c < ρ.re →
        bandChain (polynomialRootBand θ k) a b c := by
  obtain ⟨k,hk,hr⟩ := rootBand_choice K (minpoly.irreducible (IsIntegral.of_finite ℚ (θ:K)))
    hd hz hlo hlt
  refine ⟨k,hk,?_,?_⟩
  · intro N
    obtain ⟨c,hl,hc⟩ := exists_between hlo
    obtain ⟨p,hp,hn,hm⟩ := rootBand_prime_above (hr c hl hc) (max N θ.exponent)
    have hnd : ¬ p ∣ θ.exponent := fun h => (show θ.exponent < p by omega).not_ge (Nat.le_of_dvd he h)
    exact ⟨p,hp,by omega,(linearMultiplicity_eq_root_count θ hp hnd).symm.trans hm⟩
  · intro a b c ha hab hbc hc
    exact (hr.chain (rootBand_growth K _ k) ha hab hbc hc).of_tail
      (M := θ.exponent) (fun _ _ hu huv => polynomialRootBand_diff θ he k hu huv)

end FormalDerivativeRiemann.Dedekind
