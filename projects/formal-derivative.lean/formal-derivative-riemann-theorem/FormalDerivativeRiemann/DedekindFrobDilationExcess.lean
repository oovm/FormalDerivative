import FormalDerivativeRiemann.DedekindFrobIntervalDichotomy
import FormalDerivativeElementary.PaddedPowerMargin
import FormalDerivativeElementary.LogDilationBand

/-! Place the actual prime sums on the multiplicative scale needed for rounding. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal

noncomputable def logPrimeScale (B m : ℕ) : ℝ :=
  Real.log ((m:ℝ)^2 * (B:ℝ)^100)

/-- The starts are logarithms of the lower endpoints of the dilation intervals.
The same variance and group element serve every real dilation in the band. -/
def dilationPlaceExcess (P : ℚ[X]) (g : P.Gal) (q B m : ℕ) (v : ℝ≥0)
    (w C : ℝ) : Prop :=
  ∃ U : Finset ℝ, Real.log m ≤ Fintype.card P.Gal * (U.card:ℝ) ∧
    (U.card:ℝ) ≤ C * Real.log m ∧ spacedStarts U w ∧
    (∀ u ∈ U, 0 ≤ u ∧ u+w ≤ Real.log B) ∧
    ∀ s : ℝ, inLogBand U w s →
      (B:ℝ)^2 / m < placeWindowExcess P g v (Real.log q)
        (logPrimeScale B m - Real.log s) (Real.log B / 2)

theorem dilationPlaceExcess_of_family {P : ℚ[X]} {g : P.Gal} {q B J : ℕ} {v : ℝ≥0}
    {w C β : ℝ} (hB : 2 ≤ B) (hJ : 1 ≤ J) (hC : 0 < C)
    (hβ : β * (2*(J:ℝ) + 100) ≤ (J:ℝ) - 2)
    (hf : placeIntervalFamily P g v (logPrimeScale B (B^J))
      (1 / (2*(J:ℝ)+100)) (1 / (2*(J:ℝ)+100) / 2) (Real.log q) β w C) :
    dilationPlaceExcess P g q B (B^J) v w (C*102) := by
  let T := logPrimeScale B (B^J)
  have hb : 0 < B := by omega
  have hl : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hb)
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hT : T = (2*(J:ℝ)+100) * Real.log B := by
    simpa [T,logPrimeScale] using log_padded_power hb J 100
  have hm : Real.log (B^J : ℕ) = (J:ℝ) * Real.log B := by
    rw [Nat.cast_pow,Real.log_pow]
  have he : 1 / (2*(J:ℝ)+100) * T = Real.log B := by
    rw [hT,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]
  have hjl := mul_le_mul_of_nonneg_right hj hl
  have hR : Real.log B / 2 ∈ Set.Icc (1 / (2*(J:ℝ)+100) / 2 * T) (T/4) := by
    constructor
    · linarith only [he]
    · linarith only [hT,hjl,hl]
  obtain ⟨S,hlow,hup,hs,hgood⟩ := hf
  obtain ⟨U,hu,hs',hbounds,hcover⟩ := reflect_log_band (T := T) (L := Real.log B) S hs
    (fun x hx => ⟨by rw [← he]; exact (hgood x hx).1,(hgood x hx).2.1⟩)
  refine ⟨U,?_,?_,hs',hbounds,?_⟩
  · rw [hu]
    exact le_trans (show Real.log (B^J : ℕ) ≤ T by linarith only [hm,hT,hjl,hl]) hlow
  · rw [hu,mul_assoc]
    exact hup.trans (mul_le_mul_of_nonneg_left (show T ≤ 102 * Real.log (B^J : ℕ) by
      linarith only [hT,hm,hjl,hl]) hC.le)
  · intro s hs''
    obtain ⟨x,hx,hy⟩ := hcover s hs''
    have hβ' : β * (2*(J:ℝ) + (100:ℕ)) ≤ (J:ℝ) - 2 := by simpa using hβ
    exact (exp_padded_margin hβ' hB).2.trans_lt ((hgood x hx).2.2 _ hy _ hR)

end FormalDerivativeRiemann.Dedekind
