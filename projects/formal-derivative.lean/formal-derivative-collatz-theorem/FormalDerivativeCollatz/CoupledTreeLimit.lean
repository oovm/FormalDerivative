import FormalDerivativeCollatz.CoupledTreeAsymptotic

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real Filter Topology

theorem escape_error_limit {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun t : ℕ => shortcut^[t] x)) :
    Tendsto (pathError x) atTop (𝓝 (⨆ t, pathError x t)) := by
  apply tendsto_atTop_ciSup
  · apply monotone_nat_of_le_succ
    intro t
    rw [pathError_sum hx, pathError_sum hx, sum_range_succ]
    exact le_add_of_nonneg_right (log_nonneg (le_add_of_nonneg_right (tickError_bounds _).1))
  · refine ⟨joinError 0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact pathError_tail hx hi.injOn (fun j _ => by rw [pow_zero]; exact shortcut_pos_iterate hx j)

theorem forkMass_factor {x t : ℕ} (hx : 0 < x) (ho : shortcut^[t] x % 2 = 1) :
    forkMass x t 1 = treeWeight (3*shortcut^[t] x+1) 1 *
      (1+((shortcut^[t] x : ℝ)⁻¹)/3) * (x * exp (pathError x t)) := by
  have hp := shortcut_pos_iterate hx t
  have hw : (0:ℝ) < ↑(3*shortcut^[t] x+1 : ℕ) := by positivity
  simp only [forkMass, ho, ↓reduceIte, treeWeight, one_mul]
  have he : pathError x t = log (shortcut^[t] x) - log x - gain x t := by
    unfold pathError gain
    ring
  rw [he]
  simp only [exp_sub, exp_log hw, exp_log (by norm_num : (0:ℝ) < 3),
    exp_log (by positivity : (0:ℝ) < ↑x), exp_log (by positivity : (0:ℝ) < ↑(shortcut^[t] x))]
  push_cast
  field_simp

/-- The proportionality constant is the same on every infinite
subsequence of odd inputs of a fixed escape. -/
theorem forkMass_origin_limit {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun t : ℕ => shortcut^[t] x))
    {f : ℕ → ℕ} (hf : StrictMono f) (ho : ∀ i, shortcut^[f i] x % 2 = 1) :
    Tendsto (fun i => (originMin (3*shortcut^[f i] x+1) : ℝ) * forkMass x (f i) 1)
      atTop (𝓝 ((x:ℝ) * exp (⨆ t, pathError x t))) := by
  have ha := originMin_ratio_tendsto (w := fun i => 3*shortcut^[f i] x+1)
    (fun _ => Nat.succ_pos _) (originMin_fork_tendsto hi hf.injective ho)
  have hu : Tendsto (fun i => (shortcut^[f i] x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hi.nat_tendsto_atTop.comp hf.tendsto_atTop)
  have hb : Tendsto (fun i => 1+((shortcut^[f i] x : ℝ)⁻¹)/3) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_inv_atTop_zero.comp hu).div_const 3)
  have hc := ((escape_error_limit hx hi).comp hf.tendsto_atTop).rexp.const_mul (x:ℝ)
  have h := (ha.mul hb).mul hc
  rw [one_mul, one_mul] at h
  apply h.congr'
  filter_upwards with i
  dsimp only [Function.comp_apply]
  rw [forkMass_factor hx (ho i)]
  ring

end FormalDerivativeCollatz.Coupling
