import FormalDerivativeCollatz.BoundaryLinear

/-! Compare each initial bit to the mean on its dyadic descendants.
Subtract the two signed endpoint errors before applying the triangle inequality. -/

namespace FormalDerivativeCollatz

open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {P : ℕ → Prop}

noncomputable def descendantMean (P : ℕ → Prop) (k j : ℕ) : ℝ :=
  scaledBits P (k+1) j - scaledBits P k j

noncomputable def bitDeviation (P : ℕ → Prop) (c : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, |orbitBit P k - c|

theorem OrbitInvariant.signed_double (hP : OrbitInvariant P) (n : ℕ) :
    bitTotal P (2*n) - 2*bitTotal P n = ∑ k ∈ range n, edgeLeft P k := by
  rw [bitTotal,split_pairs_sum,bitTotal,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [hP.double_bit]
  unfold edgeLeft oddBit
  ring

theorem OrbitInvariant.interval_double (hP : OrbitInvariant P) {a b : ℕ} (h : a ≤ b) :
    |(bitTotal P (2*b) - 2*bitTotal P b) - (bitTotal P (2*a) - 2*bitTotal P a)| ≤
      splitMass P b - splitMass P a := by
  rw [hP.signed_double,hP.signed_double,splitMass,splitMass,← sum_Ico_eq_sub _ h,
    ← sum_Ico_eq_sub _ h]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => le_add_of_nonneg_right (abs_nonneg _))

theorem OrbitInvariant.descendant_step (hP : OrbitInvariant P) (k j : ℕ) :
    |descendantMean P k (j+1) - descendantMean P k j| ≤
      (splitMass P (2^j*(k+1)) - splitMass P (2^j*k)) / (2:ℝ)^j / 2 := by
  have hw := hP.interval_double (Nat.mul_le_mul_left (2^j) (Nat.le_succ k))
  rw [show descendantMean P k (j+1) - descendantMean P k j =
      ((bitTotal P (2*(2^j*(k+1))) - 2*bitTotal P (2^j*(k+1))) -
       (bitTotal P (2*(2^j*k)) - 2*bitTotal P (2^j*k))) / (2:ℝ)^j / 2 by
        simp only [descendantMean,scaledBits,pow_succ' (2:ℕ),mul_assoc,pow_succ (2:ℝ)]
        ring,abs_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^j),
        abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hw (by positivity)) (by norm_num)

theorem OrbitInvariant.descendant_cost (hP : OrbitInvariant P) (N j : ℕ) :
    ∑ k ∈ range N, |descendantMean P k (j+1) - descendantMean P k j| ≤
      splitMass P (2^j*N) / (2:ℝ)^j / 2 := by
  apply (sum_le_sum (s := range N) (fun k _ => hP.descendant_step k j)).trans
  rw [← sum_div,← sum_div,sum_range_sub (fun k => splitMass P (2^j*k))]
  simp [splitMass]

theorem OrbitInvariant.descendant_tendsto (hP : OrbitInvariant P) (hj : ThinJumps P) (k : ℕ) :
    Tendsto (descendantMean P k) atTop (𝓝 (bitLimit P 1)) := by
  have ht := (hP.scaled_tendsto hj (k+1)).sub (hP.scaled_tendsto hj k)
  rw [hP.limit_linear hj (k+1),hP.limit_linear hj k,Nat.cast_add,Nat.cast_one,
    add_mul,one_mul,add_sub_cancel_left] at ht
  exact ht

theorem OrbitInvariant.descendant_partial (hP : OrbitInvariant P) (N r : ℕ) :
    ∑ k ∈ range N, |orbitBit P k - descendantMean P k r| ≤
      ∑ j ∈ range r, splitMass P (2^j*N) / (2:ℝ)^j / 2 := by
  induction r with
  | zero => simp [descendantMean,scaledBits,bitTotal,sum_range_succ]
  | succ r ih =>
    rw [sum_range_succ (fun j => splitMass P (2^j*N) / (2:ℝ)^j / 2)]
    apply le_trans _ (add_le_add ih (hP.descendant_cost N r))
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [abs_sub_comm (descendantMean P k (r+1))]
    exact abs_sub_le _ _ _

theorem OrbitInvariant.deviation_bound (hP : OrbitInvariant P) (hj : ThinJumps P) (N : ℕ) :
    bitDeviation P (bitLimit P 1) N ≤
      ∑' j : ℕ, splitMass P (2^j*N) / (2:ℝ)^j / 2 := by
  have ht : Tendsto (fun r => ∑ k ∈ range N, |orbitBit P k - descendantMean P k r|)
      atTop (𝓝 (bitDeviation P (bitLimit P 1) N)) :=
    tendsto_finsetSum _ fun k _ => (tendsto_const_nhds.sub (hP.descendant_tendsto hj k)).abs
  exact le_of_tendsto_of_tendsto ht ((hP.split_series hj N).div_const 2).hasSum.tendsto_sum_nat
    (Eventually.of_forall (hP.descendant_partial N))

end FormalDerivativeCollatz
