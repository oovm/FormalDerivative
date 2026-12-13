import FormalDerivativeRiemann.DedekindBandStep

/-! Recover a counting discrepancy from the oscillation of the weighted partial sums on the same interval. The rounding loss is bounded on comparable scales. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem primeBand_accumulate {m n : ℕ} (hm : 0 < m) (hn : m ≤ n)
    {B : ℝ} (h : ∀ i, m ≤ i → i ≤ n → |primeBandError K i - primeBandError K m| ≤ B) :
    |splitResidual K n - splitResidual K m - n*(primeBandError K n - primeBandError K m)| ≤
      ((n:ℝ)-m)*B + (splitTheta K n - splitTheta K m + ((n:ℝ)-m))/m := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hprev := ih (fun i h1 h2 => h i h1 (by omega))
    have hstep := primeBand_rounding K hm hn
    have hmid := h n hn (Nat.le_succ n)
    rw [Nat.cast_succ]
    rw [abs_le] at hprev hstep hmid ⊢
    simp only [div_eq_mul_inv] at hprev hstep ⊢
    constructor <;> linarith only [hprev.1,hprev.2,hstep.1,hstep.2,hmid.1,hmid.2]

noncomputable def bandLoss : ℝ := 3 * ((Module.finrank ℚ K:ℝ) * Real.log 4 + 1)

theorem bandLoss_pos : 0 < bandLoss K := by unfold bandLoss; positivity

theorem primeBand_recover {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) (hu : n ≤ 3*m)
    {B : ℝ} (h : ∀ i, m ≤ i → i ≤ n → |primeBandError K i - primeBandError K m| ≤ B) :
    |splitResidual K n - splitResidual K m| ≤ 2*n*B + bandLoss K := by
  have hB := (abs_nonneg _).trans (h m le_rfl hn)
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hnm : (n:ℝ) ≤ 3*m := by exact_mod_cast hu
  have h0 : 0 ≤ splitTheta K m := sum_nonneg fun p h => splitWeight_nonneg K (Nat.mem_primesLE.mp h).2
  have he : (splitTheta K n - splitTheta K m + ((n:ℝ)-m))/m ≤ bandLoss K := by
    apply (div_le_iff₀ hp).mpr
    have hw : 0 ≤ (Module.finrank ℚ K:ℝ)*Real.log 4 := by positivity
    unfold bandLoss
    linarith only [splitTheta_le K n,h0,hp,hnm,mul_le_mul_of_nonneg_left hnm hw]
  have hx := primeBand_accumulate K hm hn h
  have hy := mul_le_mul_of_nonneg_left (h n hn le_rfl) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hy' : |(n:ℝ)*(primeBandError K n - primeBandError K m)| ≤ n*B := by
    rwa [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have ht := abs_add_le (splitResidual K n - splitResidual K m -
    n*(primeBandError K n - primeBandError K m)) (n*(primeBandError K n - primeBandError K m))
  rw [sub_add_cancel] at ht
  linarith only [ht,he,hx,hy',mul_nonneg hp.le hB]

end FormalDerivativeRiemann.Dedekind
