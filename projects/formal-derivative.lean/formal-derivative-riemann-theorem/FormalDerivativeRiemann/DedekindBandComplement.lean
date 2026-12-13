import FormalDerivativeRiemann.DedekindBandPersistence
import FormalDerivativeRiemann.DedekindReductionMaps

/-! Complement the degree-one multiplicity inside the same rational prime. The ordinary prime term is retained with its exact coefficient. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem rational_linear_one {p : ℕ} (hp : p.Prime) : linearMultiplicity ℚ p = 1 := by
  have hu := linearMultiplicity_le ℚ hp
  rw [Module.finrank_self] at hu
  have hl : 0 < linearMultiplicity ℚ p := by
    let P := reductionPrime ℚ hp ((Int.castRingHom (ZMod p)).comp Rat.ringOfIntegersEquiv.toRingHom)
    exact Finset.card_pos.mpr ⟨P.val,P.property⟩
  omega

variable (K : Type*) [Field K] [NumberField K]

noncomputable def complementBand (n : ℕ) : ℝ :=
  (Module.finrank ℚ K : ℝ) * primeBandError ℚ n - primeBandError K n

theorem complementBand_formula {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) :
    complementBand K n - complementBand K m =
      (∑ p ∈ Nat.primesLE n \ Nat.primesLE m,
        ((Module.finrank ℚ K - linearMultiplicity K p : ℕ) : ℝ) *
          Real.log p * ((p:ℝ)-1)/(p:ℝ)^2) -
        ((Module.finrank ℚ K:ℝ)-1)*Real.log ((n:ℝ)/m) := by
  have he : complementBand K n - complementBand K m =
      (Module.finrank ℚ K : ℝ) * (primeBandError ℚ n - primeBandError ℚ m) -
        (primeBandError K n - primeBandError K m) := by unfold complementBand; ring
  rw [he,primeBand_formula ℚ hm hn,primeBand_formula K hm hn,mul_sub,Finset.mul_sum,
    sub_sub_sub_comm,← Finset.sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun p hp => ?_
    have h := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
    rw [Nat.cast_sub (linearMultiplicity_le K h),splitWeight,splitWeight,
      rational_linear_one h, Nat.cast_one]
    ring
  · ring

end FormalDerivativeRiemann.Dedekind
