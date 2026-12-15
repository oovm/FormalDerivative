import FormalDerivativeCollatz.CoupledInverseMass

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical
noncomputable section

variable {P : ℕ → Prop} {m N : ℕ}

theorem invSet_mono (P : ℕ → Prop) (h : m ≤ N) : invSet P m ⊆ invSet P N := by
  intro y hy
  obtain ⟨hb,hy⟩ := mem_invSet.mp hy
  exact mem_invSet.mpr ⟨hb.trans h,hy⟩

theorem invMass_mono (P : ℕ → Prop) : Monotone (invMass P) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (invSet_mono P h) (fun y _ _ => invPoint_nonneg y)

theorem invMass_seed (hy : Odd m) (hu : m%3 ≠ 0) (hc : P m) : 0 < invMass P m := by
  have hm : m ∈ invSet P m := mem_invSet.mpr ⟨le_rfl,hy,hu,hc⟩
  have := Nat.odd_iff.mp hy
  exact lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr (invWeight_bounds m hu).1)
    (invSize_pos (by omega))) (single_le_sum (f := invPoint) (fun y _ => invPoint_nonneg y) hm)

theorem invMass_iterate (hp : OrbitInvariant P) (m j : ℕ) :
    (101/100:ℝ)^j * invMass P m ≤ invMass P ((2^18)^j*m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ih (by norm_num)) ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num),mul_comm _ (100:ℝ)]
    exact invMass_growth hp ((2^18)^j*m)

/-- Subtract the whole initial interval, even when some images fall back inside it. -/
theorem invMass_band (hp : OrbitInvariant P) (N : ℕ) :
    invSize N * invMass P N ≤
      100000 * ((invSet P (2^18*N) \ invSet P N).card:ℝ) := by
  let B := invSet P (2^18*N) \ invSet P N
  have hsub := invSet_mono P (Nat.le_mul_of_pos_left N (by decide : 0 < 2^18))
  have he : (∑ x ∈ B, invPoint x) + invMass P N = invMass P (2^18*N) := sum_sdiff hsub
  have hg : invMass P N ≤ 100 * ∑ x ∈ B, invPoint x := by
    linarith only [he,invMass_growth hp N]
  have hb : (∑ x ∈ B, invSize N * invPoint x) ≤ ∑ _x ∈ B, (1000:ℝ) := by
    apply sum_le_sum
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨_,ho,hu,hc⟩ := mem_invSet.mp hx
    have hlt : N < x := lt_of_not_ge (fun h => hn (mem_invSet.mpr ⟨h,ho,hu,hc⟩))
    have hs : invSize N ≤ invSize x :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlt.le) (by norm_num)
    refine le_trans (mul_le_mul_of_nonneg_right hs (invPoint_nonneg x)) ?_
    unfold invPoint
    rw [mul_div_cancel₀ _ (invSize_pos (by omega : 0 < x)).ne']
    exact_mod_cast (invWeight_bounds x hu).2
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hb
  have ht := mul_le_mul_of_nonneg_left hg (show 0 ≤ invSize N by unfold invSize; positivity)
  change _ ≤ 100000 * (B.card:ℝ)
  linarith only [ht,hb]

theorem invBand_from_seed (hp : OrbitInvariant P) (j : ℕ) (h : (2^18)^j*m ≤ N) :
    invSize N * ((101/100:ℝ)^j * invMass P m) ≤
      100000 * ((invSet P (2^18*N) \ invSet P N).card:ℝ) :=
  (mul_le_mul_of_nonneg_left ((invMass_iterate hp m j).trans (invMass_mono P h))
    (show 0 ≤ invSize N by unfold invSize; positivity)).trans (invMass_band hp N)

end

end FormalDerivativeCollatz.Coupling
