import FormalDerivativeRiemann.DedekindReadoutCompatibility

/-!
# 除 s = 1 外总有可除的缩放尺度
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 750000

variable (K : Type*) [Field K] [NumberField K]

theorem exp_log_of_scale_zero {m : ℕ} (hm : 1 < m) {s : ℂ} (he : zetaScale K m s = 0) :
    Complex.exp ((Real.log (m : ℝ) : ℂ) * ((Module.finrank ℚ K : ℂ) * (s-1))) = 1 := by
  let d := Module.finrank ℚ K
  let q := m ^ d
  have hp : 0 < q := pow_pos (zero_lt_one.trans hm) _
  have hn : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hf : dilationFactor q s = 0 :=
    (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn)
  have hz : (q : ℂ) ^ s = q := by
    have hu := (sub_eq_zero.mp hf).symm
    rw [← mul_div_assoc, mul_one, div_eq_iff (cpow_ne_zero_iff.mpr (Or.inl hn)), one_mul] at hu
    exact hu.symm
  have hlog : Complex.log (q : ℂ) = (d : ℂ) * (Real.log (m : ℝ) : ℂ) := by
    rw [← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg _)]
    simp only [q, Nat.cast_pow, Real.log_pow, ofReal_mul, ofReal_natCast]
  rw [cpow_def_of_ne_zero hn] at hz
  have heq : (Real.log (m : ℝ) : ℂ) * ((d : ℂ) * (s-1)) =
      Complex.log q * s - Complex.log q := by rw [hlog]; ring
  rw [heq, Complex.exp_sub, hz, Complex.exp_log hn, div_self hn]

private theorem small_log_gap (c : ℂ) :
    Tendsto (fun n : ℕ => ((Real.log ((n:ℝ) + 1) - Real.log (n:ℝ) : ℝ) : ℂ) * c)
      atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hh := (hi.const_add 1).log (by norm_num : (1:ℝ) + 0 ≠ 0)
  have ht := (continuous_ofReal.continuousAt.tendsto.comp hh).mul_const c
  simp only [add_zero, Real.log_one, ofReal_zero, zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply]
  rw [← Real.log_div (by positivity) hp.ne', add_div, div_self hp.ne', one_div]

theorem exists_zetaScale_nonzero {s : ℂ} (hs : s ≠ 1) :
    ∃ m : ℕ, 1 < m ∧ zetaScale K m s ≠ 0 := by
  by_contra! h
  let c := (Module.finrank ℚ K : ℂ) * (s-1)
  have hc : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') (sub_ne_zero.mpr hs)
  let z (n : ℕ) := ((Real.log ((n:ℝ)+1) - Real.log (n:ℝ) : ℝ) : ℂ) * c
  have ht : Tendsto (fun n : ℕ => (z n).im) atTop (𝓝 0) := by
    simpa only [Function.comp_def, z, zero_im] using (continuous_im.tendsto (0 : ℂ)).comp (small_log_gap c)
  obtain ⟨n,hn,hl,hu⟩ := ((eventually_gt_atTop (1:ℕ)).and
    ((ht.eventually (lt_mem_nhds (neg_lt_zero.mpr Real.pi_pos))).and
      (ht.eventually (gt_mem_nhds Real.pi_pos)))).exists
  have he : Complex.exp (z n) = 1 := by
    have h₁ := exp_log_of_scale_zero K hn (h n hn)
    have h₂ := exp_log_of_scale_zero K (show 1 < n+1 by omega) (h (n+1) (by omega))
    rw [Nat.cast_add, Nat.cast_one] at h₂
    unfold z c
    rw [ofReal_sub, sub_mul, Complex.exp_sub, h₂, h₁, div_one]
  have hz := Complex.log_exp (x := z n) hl (le_of_lt hu)
  rw [he, Complex.log_one] at hz
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : z n ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (sub_ne_zero.mpr (Real.log_lt_log hp (by linarith : (n:ℝ) < n+1)).ne')) hc
  exact hne hz.symm

end FormalDerivativeRiemann.Dedekind
