import FormalDerivativeCollatz.OneSidedVariation
import FormalDerivativeCollatz.BoundaryDensity

/-! A finite harmonic comparison. Keep both the terminal defect potential
and the isolated cells already counted, so the dyadic steps telescope. -/

namespace FormalDerivativeCollatz

open Finset Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable def adjacentChange (k : ℕ) : ℝ :=
  |orbitBit MissesOne (k+1) - orbitBit MissesOne k|

noncomputable def adjacentHarmonic (N : ℕ) : ℝ :=
  ∑ k ∈ range N, adjacentChange k / ((k:ℝ)+1)

noncomputable def isolatedHarmonic (N : ℕ) : ℝ :=
  ∑ k ∈ range N, orbitBit IsolatedMiss k / ((k:ℝ)+1)

def ThinIsolatedMisses : Prop :=
  Summable fun k : ℕ => orbitBit IsolatedMiss k / ((k:ℝ)+1)

theorem isolatedBit_nonneg (k : ℕ) : 0 ≤ orbitBit IsolatedMiss k := by
  unfold orbitBit
  split <;> norm_num

theorem isolatedCount_mono : Monotone isolatedCount :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => isolatedBit_nonneg _)

theorem isolated_block_cost {a b : ℕ} (h : a ≤ b) :
    isolatedCount b - isolatedCount a ≤ b * (isolatedHarmonic b - isolatedHarmonic a) := by
  unfold isolatedCount isolatedHarmonic
  rw [← sum_Ico_eq_sub _ h,← sum_Ico_eq_sub _ h,mul_sum]
  apply sum_le_sum
  intro i hi
  have hb : (i:ℝ)+1 ≤ b := by exact_mod_cast (mem_Ico.mp hi).2
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right hb (isolatedBit_nonneg _)

theorem adjacent_block_cost (N : ℕ) :
    (N:ℝ) * (adjacentHarmonic (2*N) - adjacentHarmonic N) ≤
      bitVariation MissesOne (2*N) := by
  unfold adjacentHarmonic
  rw [← sum_Ico_eq_sub _ (show N ≤ 2*N by omega),mul_sum]
  calc
    _ ≤ ∑ k ∈ Ico N (2*N), adjacentChange k := by
      apply sum_le_sum
      intro k hk
      have hl : (N:ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
      rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun _ _ _ => abs_nonneg _)

noncomputable def harmonicPotential (N : ℕ) : ℝ :=
  adjacentHarmonic N + (2 * defectPotential (2*N) + 20 * isolatedCount (8*N)) / (N:ℝ)

theorem harmonicPotential_step {N : ℕ} (hn : 0 < N) :
    harmonicPotential (2*N) - harmonicPotential N ≤
      160 * (isolatedHarmonic (8*(2*N)) - isolatedHarmonic (8*N)) := by
  have hp := one_sided_variation_step (2*N)
  rw [show 2*(2*(2*N)) = 8*N by omega] at hp
  have hi := isolated_block_cost (show 8*N ≤ 8*(2*N) by omega)
  push_cast at hi
  unfold harmonicPotential
  push_cast
  field_simp
  linarith [adjacent_block_cost N,isolatedCount_mono (show 2*N ≤ 8*N by omega),
    isolatedCount_mono (show 2*(2*N) ≤ 8*N by omega)]

theorem harmonicPotential_dyadic (r : ℕ) :
    harmonicPotential (2^r) ≤ harmonicPotential 1 +
      160 * (isolatedHarmonic (8*2^r) - isolatedHarmonic 8) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ']
    linarith [harmonicPotential_step (show 0 < (2:ℕ)^r by positivity)]

theorem ThinIsolatedMisses.adjacent (h : ThinIsolatedMisses) :
    Summable fun k : ℕ => adjacentChange k / ((k:ℝ)+1) := by
  unfold ThinIsolatedMisses at h
  apply summable_of_sum_range_le (c := harmonicPotential 1 +
    160 * ((∑' k : ℕ, orbitBit IsolatedMiss k / ((k:ℝ)+1)) - isolatedHarmonic 8))
    (fun k => div_nonneg (abs_nonneg _) (by positivity))
  intro n
  have hm := h.sum_le_tsum (range (8*2^n))
    (fun k _ => div_nonneg (isolatedBit_nonneg k) (by positivity))
  change isolatedHarmonic (8*2^n) ≤ _ at hm
  calc
    _ ≤ adjacentHarmonic (2^n) := sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.lt_two_pow_self (n := n)).le)
        (fun _ _ _ => div_nonneg (abs_nonneg _) (by positivity))
    _ ≤ harmonicPotential (2^n) := le_add_of_nonneg_right (div_nonneg
        (add_nonneg (mul_nonneg (by norm_num) (defectPotential_nonneg _)) (mul_nonneg (by norm_num)
        (sum_nonneg fun _ _ => isolatedBit_nonneg _))) (by positivity))
    _ ≤ _ := by linarith [harmonicPotential_dyadic n]

theorem thinIsolatedMisses_iff_adjacent :
    ThinIsolatedMisses ↔ Summable fun k : ℕ => adjacentChange k / ((k:ℝ)+1) := by
  classical
  refine ⟨ThinIsolatedMisses.adjacent,fun h => ?_⟩
  have hs := (h.comp_injective (show Function.Injective (fun k : ℕ => 2*k)
    from fun a b hab => by dsimp at hab; omega)).mul_left 2
  apply Summable.of_nonneg_of_le (fun k => div_nonneg (isolatedBit_nonneg k) (by positivity))
    _ hs
  intro k
  change orbitBit IsolatedMiss k / ((k:ℝ)+1) ≤
    2 * (adjacentChange (2*k) / (((2*k:ℕ):ℝ)+1))
  by_cases hi : IsolatedMiss k
  · have hh : ¬ MissesOne k := fun h => h hi.1
    have ha : adjacentChange (2*k) = 1 := by
      rw [adjacentChange,missesOne_invariant.double_bit]
      norm_num [orbitBit,hi.2.1,hh]
    rw [ha,orbitBit,ite_eq_left hi]
    push_cast
    field_simp
    linarith
  · rw [orbitBit,ite_eq_right hi,zero_div]
    exact mul_nonneg (by norm_num) (div_nonneg (abs_nonneg _) (by positivity))

theorem ThinIsolatedMisses.thin_jumps (h : ThinIsolatedMisses) : ThinJumps MissesOne := by
  have hs := (h.adjacent.comp_injective (show Function.Injective (fun k : ℕ => 3*k+1)
    from fun a b hab => by dsimp at hab; omega)).mul_left 3
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hs
  intro k
  change |pairJump MissesOne k| / ((k:ℝ)+1) ≤
    3 * (adjacentChange (3*k+1) / (((3*k+1:ℕ):ℝ)+1))
  rw [adjacentChange,abs_sub_comm,show 3*k+1+1 = 3*k+2 by omega,← pairJump]
  push_cast
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [abs_nonneg (pairJump MissesOne k)]

theorem missesOne_density_of_thin_isolated (h : ThinIsolatedMisses) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
      Tendsto (fun n : ℕ => bitTotal MissesOne n / n) atTop (𝓝 c) :=
  missesOne_density_zero_one h.thin_jumps

end FormalDerivativeCollatz
