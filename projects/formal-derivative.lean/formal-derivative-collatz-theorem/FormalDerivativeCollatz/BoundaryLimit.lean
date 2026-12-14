import FormalDerivativeCollatz.BoundarySeries

/-! The same dyadic limit satisfies both dilation laws. -/

namespace FormalDerivativeCollatz

open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable def scaledBits (P : ℕ → Prop) (N j : ℕ) : ℝ :=
  bitTotal P (2^j*N) / (2:ℝ)^j

noncomputable def bitLimit (P : ℕ → Prop) (N : ℕ) : ℝ :=
  limUnder atTop (scaledBits P N)

variable {P : ℕ → Prop}

theorem OrbitInvariant.scaled_step (hP : OrbitInvariant P) (N j : ℕ) :
    dist (scaledBits P N j) (scaledBits P N (j+1)) ≤
      splitMass P (2^j*N) / (2:ℝ)^j / 2 := by
  rw [Real.dist_eq,abs_sub_comm,scaledBits,scaledBits,pow_succ' (2:ℕ),mul_assoc,
    pow_succ (2:ℝ)]
  calc
    _ = |bitTotal P (2*(2^j*N)) - 2*bitTotal P (2^j*N)| / (2:ℝ)^j / 2 := by
      rw [div_div,← abs_of_pos (by positivity : (0:ℝ) < 2^j*2)] -- denominator
      rw [← abs_div]
      congr 1
      rw [abs_of_pos (by positivity : (0:ℝ) < 2^j*2)]
      ring
    _ ≤ _ := by gcongr; exact hP.double_error _

theorem OrbitInvariant.scaled_tendsto (hP : OrbitInvariant P) (hj : ThinJumps P) (N : ℕ) :
    Tendsto (scaledBits P N) atTop (𝓝 (bitLimit P N)) := by
  have hc := cauchySeq_of_dist_le_of_summable _ (hP.scaled_step N)
    ((hP.split_series hj N).div_const 2)
  exact hc.tendsto_limUnder

theorem OrbitInvariant.limit_double (hP : OrbitInvariant P) (hj : ThinJumps P) (N : ℕ) :
    bitLimit P (2*N) = 2*bitLimit P N := by
  have ht := ((hP.scaled_tendsto hj N).comp (tendsto_add_atTop_nat 1)).const_mul (2:ℝ)
  apply tendsto_nhds_unique (hP.scaled_tendsto hj (2*N))
  apply ht.congr'
  filter_upwards with j
  simp only [Function.comp_apply,scaledBits,pow_succ,mul_assoc]
  ring

theorem bitVariation_mono (P : ℕ → Prop) : Monotone (bitVariation P) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => abs_nonneg _)

theorem OrbitInvariant.limit_triple (hP : OrbitInvariant P) (hj : ThinJumps P) (N : ℕ) :
    bitLimit P (3*N) = 3*bitLimit P N := by
  have ht := ((hP.scaled_tendsto hj (3*N)).sub
    ((hP.scaled_tendsto hj N).const_mul (3:ℝ))).abs
  have hz := (((hP.split_series hj (2*N)).tendsto_atTop_zero.const_mul (2:ℝ)).add
    ((hP.split_series hj N).tendsto_atTop_zero.const_mul (3:ℝ)))
  simp only [mul_zero,add_zero] at hz
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply tendsto_nhds_unique ht
  refine squeeze_zero (fun j => abs_nonneg _) (fun j => ?_) hz
  simp only [scaledBits,← mul_div_assoc,← sub_div,abs_div,abs_of_pos (by positivity :
    (0:ℝ) < 2^j),← add_div]
  rw [mul_left_comm (2^j) 3,mul_left_comm (2^j) 2]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (hP.triple_error _).trans
  rw [← hP.variation_exact (2*(2^j*N))]
  exact add_le_add (mul_le_mul_of_nonneg_left (bitVariation_mono P
    (show 3*(2^j*N) ≤ 2*(2*(2^j*N)) by omega)) (by norm_num : (0:ℝ) ≤ 2)) le_rfl

theorem OrbitInvariant.limit_lipschitz (hP : OrbitInvariant P) (hj : ThinJumps P)
    (m n : ℕ) : |bitLimit P n - bitLimit P m| ≤ |(n:ℝ) - m| := by
  have hle (a b j : ℕ) (h : a ≤ b) :
      |scaledBits P b j - scaledBits P a j| ≤ |(b:ℝ) - a| := by
    have hm := Nat.mul_le_mul_left (2^j) h
    obtain ⟨h₁,h₂⟩ := bitTotal_lipschitz P hm
    rw [Nat.cast_sub hm] at h₂
    push_cast at h₂
    rw [scaledBits,scaledBits,← sub_div,abs_of_nonneg
      (div_nonneg (sub_nonneg.mpr h₁) (by positivity)),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),div_le_iff₀ (by positivity)]
    linarith
  apply le_of_tendsto ((hP.scaled_tendsto hj n).sub (hP.scaled_tendsto hj m)).abs
  filter_upwards with j
  rcases le_total m n with h|h
  · exact hle m n j h
  · simpa only [abs_sub_comm (scaledBits P m j),abs_sub_comm (m:ℝ)] using hle n m j h

end FormalDerivativeCollatz
