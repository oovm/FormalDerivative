import FormalDerivativeCollatz.PrefixIntegral

/-! Even a positive measure of paths that eventually avoid one isolated
pattern forces a zero-one law for ordinary integer counts. -/

namespace FormalDerivativeCollatz

open Set MeasureTheory Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {P : ℕ → Prop} {c : ℝ}

theorem density_of_stable_bits (hc : c = 0 ∨ c = 1)
    (h : ∀ᵐ x : ℝ, 0 < x → ∀ᶠ j in atTop, orbitBit P (dyadicPrefix x j) = c) :
    Tendsto (fun n : ℕ => bitTotal P n / n) atTop (𝓝 c) := by
  have hg : Tendsto (fun n : ℕ => Nat.log 2 n+1) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2^k)] with n hn
    exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.le_succ _)
  have ht := ((prefixTest_tendsto hc h).comp hg).const_mul (2:ℝ)
  rw [mul_zero] at ht
  apply tendsto_iff_dist_tendsto_zero.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg)
  exact (eventually_gt_atTop 0).mono fun n hn =>
    (count_density_distance P c hn).trans (bitDeviation_next_power P c hn)

theorem AlmostStable.density_one (h : AlmostStable P) :
    Tendsto (fun n : ℕ => bitTotal P n / n) atTop (𝓝 1) := by
  apply density_of_stable_bits (Or.inr rfl)
  filter_upwards [h] with x hx hp
  filter_upwards [hx hp] with j hj
  simp [orbitBit,hj]

theorem density_zero_of_stable_opposite (h : AlmostStable (fun n => ¬ P n)) :
    Tendsto (fun n : ℕ => bitTotal P n / n) atTop (𝓝 0) := by
  apply density_of_stable_bits (Or.inl rfl)
  filter_upwards [h] with x hx hp
  filter_upwards [hx hp] with j hj
  simp [orbitBit,hj]

theorem OrbitInvariant.density_of_avoidance (hP : OrbitInvariant P)
    (h : volume {x : ℝ | 0 < x ∧ ¬ RepeatedOpposite P x} ≠ 0) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
      Tendsto (fun n : ℕ => bitTotal P n / n) atTop (𝓝 c) := by
  rcases hP.stable_of_avoidance h with hp|hn
  · exact ⟨1,Or.inr rfl,hp.density_one⟩
  · exact ⟨0,Or.inl rfl,density_zero_of_stable_opposite hn⟩

theorem missesOne_density_of_path_avoidance
    (h : volume {x : ℝ | 0 < x ∧ ∀ᶠ j in atTop, ¬ IsolatedMiss (dyadicPrefix x j)} ≠ 0) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
      Tendsto (fun n : ℕ => bitTotal MissesOne n / n) atTop (𝓝 c) := by
  have hi : OrbitInvariant HitsOne := fun n => (hitsOne_iff_iterate n 1).symm
  have he : volume {x : ℝ | 0 < x ∧ ¬ RepeatedOpposite HitsOne x} ≠ 0 := by
    simpa only [RepeatedOpposite,not_frequently,IsolatedMiss,IsolatedOpposite,MissesOne] using h
  rcases hi.stable_of_avoidance he with hp|hn
  · have hn' : AlmostStable (fun n => ¬ MissesOne n) := by
      simpa only [MissesOne,not_not] using hp
    exact ⟨0,Or.inl rfl,density_zero_of_stable_opposite hn'⟩
  · exact ⟨1,Or.inr rfl,AlmostStable.density_one (P := MissesOne) hn⟩

end FormalDerivativeCollatz
