import FormalDerivativeRiemann.DedekindTerminalRemainder

/-! A vanishing Abel boundary value rules out either eventual sign separated from zero. The weights are positive and decreasing on the nonzero indices. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem weighted_tail (g w : ℕ → ℝ) (c : ℝ) {m : ℕ}
    (hd : ∀ i ≥ m, w (i+1) ≤ w i)
    (hg : ∀ i ≥ m, c ≤ ∑ j ∈ range i, g j) (n : ℕ) (hn : m ≤ n) :
    (∑ i ∈ range m, w i * g i) - w m * ((∑ i ∈ range m, g i) - c) ≤
      (∑ i ∈ range n, w i * g i) - w n * ((∑ i ∈ range n, g i) - c) := by
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    apply ih.trans
    rw [sum_range_succ,sum_range_succ]
    have h := mul_nonneg (sub_nonneg.mpr (hd n hn))
      (sub_nonneg.mpr (hg (n+1) (by omega)))
    rw [sum_range_succ] at h
    linarith only [h]

theorem abel_no_positive_tail (g : ℕ → ℝ) (F : ℝ → ℝ)
    (hF : Tendsto F (𝓝[>] 1) (𝓝 0))
    (hs : ∀ s : ℝ, 1 < s → HasSum (fun i : ℕ => (i:ℝ)^(1-s) * g i) (F s))
    (hg0 : g 0 = 0) {c : ℝ} (hc : 0 < c) :
    ∃ᶠ n : ℕ in atTop, (∑ i ∈ range n, g i) < c := by
  by_contra h
  have he : ∀ᶠ n : ℕ in atTop, c ≤ ∑ i ∈ range n, g i := by
    simpa only [not_frequently,not_lt] using h
  obtain ⟨m,hm⟩ := eventually_atTop.mp (he.and (eventually_ge_atTop 1))
  have hm0 : 0 < m := (hm m le_rfl).2
  have ht (i : ℕ) : Tendsto (fun s : ℝ => (i:ℝ)^(1-s) * g i) (𝓝[>] 1) (𝓝 (g i)) := by
    by_cases hi : i = 0
    · simp [hi,hg0]
    have hpow := (tendsto_const_nhds (x := (i:ℝ))).rpow
      ((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1))) (Or.inl (by positivity))
    simpa using hpow.mul_const (g i)
  have hsum := tendsto_finsetSum (range m) (fun i _ => ht i)
  have hw : Tendsto (fun s : ℝ => (m:ℝ)^(1-s)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (m:ℝ))).rpow
      ((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1))) (Or.inl (by positivity))
  have hall := hsum.sub (hw.mul_const ((∑ i ∈ range m, g i) - c))
  have hle := le_of_tendsto_of_tendsto hall hF (by
    filter_upwards [self_mem_nhdsWithin] with s hs'
    change 1 < s at hs'
    apply ge_of_tendsto ((hs s hs').tendsto_sum_nat)
    filter_upwards [eventually_ge_atTop m] with n hn
    apply (weighted_tail g (fun i => (i:ℝ)^(1-s)) c
      (fun i hi => Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hm0.trans_le hi)
        (by exact_mod_cast Nat.le_succ i) (by linarith)) (fun i hi => (hm i hi).1) n hn).trans
    exact sub_le_self _ (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sub_nonneg.mpr (hm n hn).1)))
  linarith

end FormalDerivativeRiemann.Dedekind
