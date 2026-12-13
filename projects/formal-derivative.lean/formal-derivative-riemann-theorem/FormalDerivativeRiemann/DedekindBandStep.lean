import FormalDerivativeRiemann.DedekindMovingPrimeBlock

/-! The logarithmic derivative gives the degree-one prime weights. Inverting the band weight leaves a positive, explicitly bounded rounding term. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem band_log_step {x : ℝ} (hx : 0 < x) :
    0 ≤ (x+1) * (Real.log (x+1) - Real.log x) - 1 ∧
    (x+1) * (Real.log (x+1) - Real.log x) - 1 ≤ 1/x := by
  have hp : 0 < x+1 := by positivity
  have h := div_pos hp hx
  rw [← Real.log_div hp.ne' hx.ne']
  have hl := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h) hp.le
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hp.le
  rw [inv_div,mul_sub,mul_one,mul_div_cancel₀ _ hp.ne'] at hl
  rw [show (x+1)/x-1 = 1/x by field_simp; ring,mul_one_div] at hu
  constructor
  · linarith only [hl]
  · have he : (x+1)/x = 1+1/x := by field_simp
    linarith only [hu,he]

variable (K : Type*) [Field K] [NumberField K]

noncomputable def primeBandError (n : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE n, splitWeight K p * ((p:ℝ)-1) / (p:ℝ)^2) - Real.log n

noncomputable def splitResidual (n : ℕ) : ℝ := splitTheta K n - n

theorem primeBand_step (n : ℕ) :
    primeBandError K (n+1) - primeBandError K n =
      (splitTheta K (n+1) - splitTheta K n) * n / ((n:ℝ)+1)^2 -
        (Real.log ((n:ℝ)+1) - Real.log n) := by
  unfold primeBandError splitTheta
  rw [Nat.primesLE_succ]
  split
  · rw [sum_insert (Nat.notMem_primesLE n),sum_insert (Nat.notMem_primesLE n),
      Nat.cast_add,Nat.cast_one]
    ring
  · rw [Nat.cast_add,Nat.cast_one]
    ring

theorem splitTheta_step (n : ℕ) : 0 ≤ splitTheta K (n+1) - splitTheta K n := by
  unfold splitTheta
  rw [Nat.primesLE_succ]
  split
  next h =>
    rw [sum_insert (Nat.notMem_primesLE n),add_sub_cancel_right]
    exact splitWeight_nonneg K h
  next => exact sub_nonneg.mpr le_rfl

theorem primeBand_rounding {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) :
    |splitResidual K (n+1) - splitResidual K n -
      ((n:ℝ)+1) * (primeBandError K (n+1) - primeBandError K n)| ≤
        (splitTheta K (n+1) - splitTheta K n + 1) / m := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (hm.trans_le hn)
  have hmp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hmn : (m:ℝ) ≤ n := Nat.cast_le.mpr hn
  obtain ⟨hl,hu⟩ := band_log_step hp
  have hθ := splitTheta_step K n
  rw [primeBand_step,splitResidual,splitResidual,Nat.cast_add,Nat.cast_one]
  have he : ∀ A B L : ℝ, A-((n:ℝ)+1)-(B-n) - ((n:ℝ)+1)*((A-B)*n/((n:ℝ)+1)^2-L)
      = (A-B)/((n:ℝ)+1) + (((n:ℝ)+1)*L-1) := by
    intro A B L
    field_simp
    ring
  rw [he,abs_of_nonneg (add_nonneg (div_nonneg hθ (by positivity)) hl),add_div]
  exact add_le_add (div_le_div_of_nonneg_left hθ hmp (by linarith))
    (hu.trans (div_le_div_of_nonneg_left zero_le_one hmp hmn))

end FormalDerivativeRiemann.Dedekind
