import FormalDerivativeCollatz.IsolatedDensity

/-! Localize the one-sided variation inequality before summing over
dyadic scales. The slack is monotone, even on cells with mixed ends. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable def coneMass (f : ℕ → ℝ) (a b j : ℕ) : ℝ :=
  (f (2^j*b) - f (2^j*a)) / (2:ℝ)^j

def ThinCone (f : ℕ → ℝ) (a b : ℕ) : Prop := Summable (coneMass f a b)

theorem variation_mono : Monotone (bitVariation MissesOne) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => abs_nonneg _)

theorem potential_mono : Monotone defectPotential := by
  have hm : Monotone defectCount := by
    intro a b hab
    apply sum_le_sum_of_subset_of_nonneg (range_mono hab)
    intro k _ _
    unfold cellDefect orbitBit
    split <;> norm_num
  intro a b hab
  unfold defectPotential
  have h₂ := Nat.mul_le_mul_left 2 hab
  linarith [variation_mono hab,hm h₂,hm (Nat.mul_le_mul_left 2 h₂)]

theorem recovery_increment (k : ℕ) :
    cellRecovery (2*k+1) ≤ recoveryCount (2*(k+1)) - recoveryCount (2*k) ∧
    cellRecovery (2*(2*k+1)) ≤
      recoveryCount (2*(2*(k+1))) - recoveryCount (2*(2*k)) := by
  unfold recoveryCount
  simp only [split_pairs_sum,sum_range_succ]
  constructor <;> linarith [(recovery_controls_children (2*k)).1,
    (recovery_controls_children (2*(2*k))).1,(recovery_controls_children (2*(2*k)+1)).1,
    (recovery_controls_children (2*(2*k+1)+1)).1]

theorem variation_slack_mono :
    Monotone (fun n => 2*defectPotential n + 2*isolatedCount n + 4*isolatedCount (2*n) +
      4*isolatedCount (2*(2*n)) - defectPotential (2*n) - bitVariation MissesOne n) := by
  apply monotone_nat_of_le_succ
  intro k
  have hd : bitVariation MissesOne (2*(k+1)) - bitVariation MissesOne (2*k) ≤
      bitVariation MissesOne (k+1) - bitVariation MissesOne k +
      2*(isolatedCount (k+1) - isolatedCount k) +
      2*(recoveryCount (2*(k+1)) - recoveryCount (2*k)) +
      2*(recoveryCount (2*(2*(k+1))) - recoveryCount (2*(2*k))) := by
    rw [missesOne_invariant.variation_exact,missesOne_invariant.variation_exact]
    simp only [splitMass,bitVariation,isolatedCount,sum_range_succ]
    linarith [one_sided_cell_bound k,(recovery_increment k).1,(recovery_increment k).2]
  dsimp only [defectPotential]
  linarith [defect_balance (2*k),defect_balance (2*(k+1)),
    defect_balance (2*(2*k)),defect_balance (2*(2*(k+1)))]

variable {a b : ℕ}

theorem coneMass_nonneg {f : ℕ → ℝ} (hf : Monotone f) (hab : a ≤ b) (j : ℕ) :
    0 ≤ coneMass f a b j :=
  div_nonneg (sub_nonneg.mpr (hf (Nat.mul_le_mul_left _ hab))) (by positivity)

theorem cone_variation_step (hab : a ≤ b) (j : ℕ) :
    coneMass (bitVariation MissesOne) a b j ≤
      2 * coneMass defectPotential a b j - 2 * coneMass defectPotential a b (j+1) +
      (2 * coneMass isolatedCount a b j + 8 * coneMass isolatedCount a b (j+1) +
       16 * coneMass isolatedCount a b (j+2)) := by
  have h := variation_slack_mono (Nat.mul_le_mul_left (2^j) hab)
  dsimp only at h
  unfold coneMass
  simp only [pow_succ' (2:ℕ),mul_assoc (2:ℕ),pow_succ (2:ℝ),← div_div]
  have hh := div_le_div_of_nonneg_right h (show 0 ≤ (2:ℝ)^j by positivity)
  simp only [sub_div,add_div,mul_div_assoc] at hh
  simp only [sub_div]
  linarith

theorem ThinCone.variation (hab : a ≤ b) (h : ThinCone isolatedCount a b) :
    ThinCone (bitVariation MissesOne) a b := by
  let f j := 2 * coneMass isolatedCount a b j + 8 * coneMass isolatedCount a b (j+1) +
       16 * coneMass isolatedCount a b (j+2)
  have hf : Summable f :=
    ((Summable.mul_left 2 h).add (((summable_nat_add_iff 1).mpr h).mul_left 8)).add
      (((summable_nat_add_iff 2).mpr h).mul_left 16)
  have hpos : ∀ j, 0 ≤ f j := by
    intro j
    unfold f
    have hp := coneMass_nonneg isolatedCount_mono hab
    linarith [hp j,hp (j+1),hp (j+2)]
  apply summable_of_sum_range_le (c := 2 * coneMass defectPotential a b 0 + ∑' j, f j)
    (coneMass_nonneg variation_mono hab)
  intro r
  have ht : ∑ j ∈ range r, coneMass (bitVariation MissesOne) a b j ≤
      ∑ j ∈ range r, (2 * coneMass defectPotential a b j -
        2 * coneMass defectPotential a b (j+1) + f j) :=
    sum_le_sum (fun j _ => cone_variation_step hab j)
  rw [sum_add_distrib,sum_range_sub' (fun j => 2 * coneMass defectPotential a b j)] at ht
  linarith [hf.sum_le_tsum (range r) (fun j _ => hpos j),coneMass_nonneg potential_mono hab r]

end FormalDerivativeCollatz
