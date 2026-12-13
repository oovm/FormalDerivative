import FormalDerivativeRiemann.DedekindBandDeficit

/-! Transfer a negative anomaly to the complementary multiplicities on the same rectangle unless ordinary primes themselves have persistent deficits. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem complementBand_transfer {a : ℝ} (hQ : ¬ bandSurplus (-primeBandError ℚ) a)
    (hK : bandSurplus (-primeBandError K) a) : bandSurplus (complementBand K) a := by
  obtain ⟨D,hD,M,hM⟩ := ordinary_deficit_bound hQ
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 ≤ d := Nat.cast_nonneg _
  intro C hC N
  obtain ⟨n,l,r,hn,hn₂,hl,hs,hr,h⟩ :=
    hK (C+d*D) (by positivity) (max M N)
  obtain ⟨hm,hn'⟩ := max_le_iff.mp hn
  refine ⟨n,l,r,hn',hn₂,hl,hs,hr,?_⟩
  intro u hu v hv
  have he := h u hu v hv
  obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp hv
  have hq := hM n hm hn₂ u v (by omega) (by omega) (by omega)
  simp only [Pi.neg_apply] at he
  change _ < (d * primeBandError ℚ v - primeBandError K v) -
    (d * primeBandError ℚ u - primeBandError K u)
  linarith only [he,mul_le_mul_of_nonneg_left hq hd]

theorem bandSurplus_trichotomy {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) :
    bandSurplus (primeBandError K) a ∨ bandSurplus (complementBand K) a ∨
      bandSurplus (-primeBandError ℚ) a := by
  obtain ⟨sgn,hs⟩ := primeBand_persistent K hz hlt ha hρ
  cases sgn
  · right
    by_cases hq : bandSurplus (-primeBandError ℚ) a
    · exact Or.inr hq
    left
    apply complementBand_transfer K hq
    intro C hc N
    obtain ⟨n,l,r,hn,hn₂,hl,he,hr,h⟩ := hs C hc N
    refine ⟨n,l,r,hn,hn₂,hl,he,hr,?_⟩
    intro u hu v hv
    simpa only [Bool.false_eq_true,↓reduceIte,Pi.neg_apply,neg_sub_neg] using h u hu v hv
  · left
    simpa only [bandSurplus,↓reduceIte] using hs

end FormalDerivativeRiemann.Dedekind
