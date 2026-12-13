import FormalDerivativeRiemann.DedekindPairLogLoss
import FormalDerivativeRiemann.DedekindPairLogSum
import FormalDerivativeRiemann.DedekindDegreeOneLower

/-! The cubic error is sharp on every sufficiently late interval of any
fixed positive width, in every number field. The lower bound counts only
cubes of rational primes carrying degree-one places. -/

namespace FormalDerivativeRiemann.Dedekind
open NumberField Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem pairLogSum_cube_lower (b X : ℝ) :
    degreeOneSum K (b/3) (X/3) * Real.exp (-2*X/3) ≤
      mangoldtSum K b X - pairLogSum K b X := by
  let S := linearIntervalPrimes (b/3) (X/3)
  have hsub : S.image (fun p => p^3) ⊆ normInterval b X := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hpr,hl,hu⟩ := mem_linearIntervalPrimes.mp hp
    rw [mem_normInterval,Nat.cast_pow,Real.log_pow]
    norm_num
    exact ⟨one_le_pow₀ hpr.one_le,by linarith,by linarith⟩
  rw [mangoldtSum,pairLogSum,← sum_sub_distrib,degreeOneSum,sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · rw [sum_image (Nat.pow_left_injective (by decide : (3:ℕ) ≠ 0)).injOn]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpr,_,hu⟩ := mem_linearIntervalPrimes.mp hp
    have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
    have he : Real.exp (-2*X/3) ≤ ((p:ℝ)^2)⁻¹ := by
      rw [← Real.exp_log (pow_pos hpos 2),← Real.exp_neg,Real.exp_le_exp,Real.log_pow]
      norm_num
      linarith
    rw [← normMangoldt_at_prime K hpr,← sub_div,Nat.cast_pow]
    calc
      _ ≤ ‖normMangoldt K p‖ / p * ((p:ℝ)^2)⁻¹ :=
        mul_le_mul_of_nonneg_left he (div_nonneg (norm_nonneg _) hpos.le)
      _ = ‖normMangoldt K p‖ / (p:ℝ)^3 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (pairLogWeight_cube_loss K hpr) (by positivity)
  · intro n hn _
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (pairLogWeight_bound K (mem_normInterval.mp hn).1) (Nat.cast_nonneg _))

theorem pairLogSum_cubic_sharp {b c : ℝ} (hb : 0 < b) (hc : c < b/3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      c * Real.exp (-2*X/3) < mangoldtSum K b X - pairLogSum K b X ∧
      mangoldtSum K b X - pairLogSum K b X ≤ C * Real.exp (-2*X/3) := by
  obtain ⟨A,hA,hup⟩ := pairLogSum_cubic_error K
  refine ⟨A * Real.exp b,by positivity,?_⟩
  have ht : Tendsto (fun X : ℝ => X/3) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually (degreeOneSum_eventually_gt K (by positivity) hc),
    eventually_ge_atTop (0:ℝ)] with X hx hX
  refine ⟨(mul_lt_mul_of_pos_right hx (Real.exp_pos _)).trans_le (pairLogSum_cube_lower K b X),?_⟩
  rw [mul_assoc,← Real.exp_add,show b + -2*X/3 = b - 2*X/3 by ring]
  exact hup b X hX

end FormalDerivativeRiemann.Dedekind
