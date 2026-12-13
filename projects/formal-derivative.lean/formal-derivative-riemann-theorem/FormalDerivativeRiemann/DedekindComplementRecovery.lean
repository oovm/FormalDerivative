import FormalDerivativeRiemann.DedekindComplementTerminal

/-! Subtract the two Euler counts before summation; reversing the number field term reverses its rounding inequality. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def complementResidual (n : ℕ) : ℝ :=
  (Module.finrank ℚ K:ℝ) * splitResidual ℚ n - splitResidual K n

theorem complementBand_backward {m n : ℕ} (hm : 0 < m) (hn : m ≤ n)
    {T B : ℝ} (h : ∀ i, m ≤ i → i ≤ n → T - complementBand K i ≤ B) :
    complementResidual K n - complementResidual K m + n * (T - complementBand K n) ≤
      n * B + (Module.finrank ℚ K:ℝ) *
        ((splitTheta ℚ n - splitTheta ℚ m + ((n:ℝ)-m))/m) +
        (splitTheta K n - splitTheta K m + ((n:ℝ)-m))/m := by
  induction n,hn using Nat.le_induction with
  | base =>
    simpa using mul_le_mul_of_nonneg_left (h m le_rfl le_rfl) (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  | succ n hn ih =>
    have hp := ih (fun i hi hj => h i hi (by omega))
    have hq := mul_le_mul_of_nonneg_left (abs_le.mp (primeBand_rounding ℚ hm hn)).2
      (Nat.cast_nonneg (Module.finrank ℚ K) : (0:ℝ) ≤ _)
    have hk := (abs_le.mp (primeBand_rounding K hm hn)).1
    have hw := h n hn (Nat.le_succ n)
    rw [Nat.cast_succ]
    simp only [complementResidual,complementBand,div_eq_mul_inv] at hp hq hk hw ⊢
    linarith only [hp,hq,hk,hw]

theorem primeBand_rounding_loss {m n : ℕ} (hm : 0 < m) (hu : n ≤ 3*m) :
    (splitTheta K n - splitTheta K m + ((n:ℝ)-m))/m ≤ bandLoss K := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hnm : (n:ℝ) ≤ 3*m := by exact_mod_cast hu
  have h0 : 0 ≤ splitTheta K m :=
    sum_nonneg fun p h => splitWeight_nonneg K (Nat.mem_primesLE.mp h).2
  apply (div_le_iff₀ hp).mpr
  have hw : 0 ≤ (Module.finrank ℚ K:ℝ)*Real.log 4 := by positivity
  unfold bandLoss
  linarith only [splitTheta_le K n,h0,hp,hnm,mul_le_mul_of_nonneg_left hnm hw]

theorem complementBand_recover_upper {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) (hu : n ≤ 3*m)
    {B : ℝ} (h : ∀ i, m ≤ i → i ≤ n → complementBand K n - complementBand K i ≤ B) :
    complementResidual K n - complementResidual K m ≤
      n*B + ((Module.finrank ℚ K:ℝ) * bandLoss ℚ + bandLoss K) := by
  have he := complementBand_backward K hm hn h
  rw [sub_self,mul_zero,add_zero,add_assoc] at he
  refine he.trans (add_le_add le_rfl (add_le_add ?_ (primeBand_rounding_loss K hm hu)))
  exact mul_le_mul_of_nonneg_left (primeBand_rounding_loss ℚ hm hu) (Nat.cast_nonneg _)

end FormalDerivativeRiemann.Dedekind
