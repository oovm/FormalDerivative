import FormalDerivativeRiemann.DedekindBandChoice

/-! Sum toward a fixed terminal value. Only upward increments enter the bound; large negative variations are allowed. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem primeBand_backward {m n : ℕ} (hm : 0 < m) (hn : m ≤ n)
    {T B : ℝ} (h : ∀ i, m ≤ i → i ≤ n → T - primeBandError K i ≤ B) :
    splitResidual K n - splitResidual K m + n * (T - primeBandError K n) ≤
      n * B + (splitTheta K n - splitTheta K m + ((n:ℝ)-m))/m := by
  induction n,hn using Nat.le_induction with
  | base =>
    simpa using mul_le_mul_of_nonneg_left (h m le_rfl le_rfl) (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  | succ n hn ih =>
    have hp := ih (fun i hi hj => h i hi (by omega))
    have he := (abs_le.mp (primeBand_rounding K hm hn)).2
    have hw := h n hn (Nat.le_succ n)
    rw [Nat.cast_succ]
    simp only [div_eq_mul_inv] at hp he ⊢
    linarith only [hp,he,hw]

theorem primeBand_recover_upper {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) (hu : n ≤ 3*m)
    {B : ℝ} (h : ∀ i, m ≤ i → i ≤ n → primeBandError K n - primeBandError K i ≤ B) :
    splitResidual K n - splitResidual K m ≤ n*B + bandLoss K := by
  have he := primeBand_backward K hm hn h
  rw [sub_self,mul_zero,add_zero] at he
  refine he.trans (add_le_add le_rfl ?_)
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hnm : (n:ℝ) ≤ 3*m := by exact_mod_cast hu
  have h0 : 0 ≤ splitTheta K m :=
    sum_nonneg fun p h => splitWeight_nonneg K (Nat.mem_primesLE.mp h).2
  apply (div_le_iff₀ hp).mpr
  have hw : 0 ≤ (Module.finrank ℚ K:ℝ)*Real.log 4 := by positivity
  unfold bandLoss
  linarith only [splitTheta_le K n,h0,hp,hnm,mul_le_mul_of_nonneg_left hnm hw]

end FormalDerivativeRiemann.Dedekind
