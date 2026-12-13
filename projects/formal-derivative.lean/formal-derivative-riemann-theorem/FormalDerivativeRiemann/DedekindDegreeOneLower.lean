import FormalDerivativeRiemann.DedekindDegreeOneSum
import FormalDerivativeRiemann.DedekindFrobIntervalLower

/-! A lower mean for the actual half-open prime sum. Shrink only the
open upper end before applying the scaled interval theorem. -/

namespace FormalDerivativeRiemann.Dedekind
open NumberField Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

variable (K : Type*) [Field K] [NumberField K]

theorem degreeOneSum_eventually_gt {b c : ℝ} (hb : 0 < b) (hc : c < b) :
    ∀ᶠ X : ℝ in atTop, c < degreeOneSum K b X := by
  obtain ⟨d,hd,hd'⟩ := exists_between (show max 0 c < b from max_lt hb hc)
  have hd0 : 0 < d := lt_of_le_of_lt (le_max_left _ _) hd
  have hcd : c < d := lt_of_le_of_lt (le_max_right _ _) hd
  have hab : Real.exp (-b) < Real.exp (d-b) := Real.exp_lt_exp.mpr (by linarith)
  have hh : c < Real.log (Real.exp (d-b)) - Real.log (Real.exp (-b)) := by
    rw [Real.log_exp,Real.log_exp]
    linarith
  have ht := tendsto_inv_atTop_nhdsGT_zero.comp Real.tendsto_exp_atTop
  filter_upwards [ht.eventually (linear_interval_lower K (Real.exp_pos _) hab hh)] with X hX
  let S := scaledInterval (Real.exp (-b)) (Real.exp (d-b)) (Real.exp X)⁻¹
  change c < ∑ p ∈ S, linearLogWeight K p at hX
  have hsub : S.filter Nat.Prime ⊆ linearIntervalPrimes b X := by
    intro p hp
    obtain ⟨hmem,hp⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := (mem_scaledInterval (Real.exp_pos _) hab
      (inv_pos.mpr (Real.exp_pos X)) p).mp hmem
    have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    rw [← Real.exp_log hpos,← Real.exp_neg,← Real.exp_add,Real.exp_lt_exp] at hlo
    rw [← Real.exp_log hpos,← Real.exp_neg,← Real.exp_add,Real.exp_le_exp] at hhi
    exact mem_linearIntervalPrimes.mpr ⟨hp,by linarith,by linarith⟩
  have he : ∑ p ∈ S, linearLogWeight K p = ∑ p ∈ S.filter Nat.Prime, linearLogWeight K p := by
    rw [sum_filter]
    exact sum_congr rfl fun p _ => by by_cases hp : p.Prime <;> simp [linearLogWeight,hp]
  rw [he] at hX
  unfold degreeOneSum
  refine hX.trans_le (le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hsub ?_))
  · intro p hp
    have hpr := (mem_filter.mp hp).2
    have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
    have hw := mul_nonneg (Nat.cast_nonneg (α := ℝ) (linearMultiplicity K p))
      (Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast hpr.one_le))
    rw [linearLogWeight,ite_eq_left hpr]
    field_simp
    nlinarith
  · intro p hp _
    have hpr := (mem_linearIntervalPrimes.mp hp).1
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast hpr.one_le))) (Nat.cast_nonneg _)

end FormalDerivativeRiemann.Dedekind
