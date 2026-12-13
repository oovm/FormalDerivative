module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

public section

/-! A discrete lower transfer from mean increments to a multiplicative interval.
The shift by two absorbs the local correction (k-1)/k without discarding a fixed
fraction of the leading term. -/
namespace FormalDerivativeElementary
open Finset Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

@[expose] noncomputable def shiftedMean (F : ℕ → ℝ) (n : ℕ) : ℝ := F n / (n + 2 : ℝ)

theorem shiftedMean_limit {F : ℕ → ℝ} {d : ℝ}
    (h : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 d)) :
    Tendsto (shiftedMean F) atTop (𝓝 d) := by
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim := h.div (ht.const_add 1) (by norm_num)
  rw [add_zero, div_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  change F n / (n:ℝ) / (1 + 2 / (n:ℝ)) = F n / ((n:ℝ)+2)
  field_simp

private theorem log_interval_step {F w : ℕ → ℝ} {l : ℝ} (hl : 0 ≤ l) {n : ℕ}
    (hn : 1 ≤ n) (hlo : l ≤ shiftedMean F n)
    (hinc : 0 ≤ F (n+1) - F n)
    (hw : (F (n+1) - F n) * ((n:ℝ)+1-1)/((n:ℝ)+1)^2 ≤ w (n+1)) :
    shiftedMean F (n+1) - shiftedMean F n +
      l * (Real.log ((n:ℝ)+1+3) - Real.log ((n:ℝ)+3)) ≤ w (n+1) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.log ((n:ℝ)+1+3) - Real.log ((n:ℝ)+3) ≤ 1 / ((n:ℝ)+3) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith
  have hs : (F (n+1) - F n) / ((n:ℝ)+3) ≤ w (n+1) := by
    refine le_trans ?_ hw
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg hinc (sub_nonneg.mpr hn')]
  calc
    _ ≤ shiftedMean F (n+1) - shiftedMean F n + shiftedMean F n / ((n:ℝ)+3) := by
      apply add_le_add_right
      exact (mul_le_mul_of_nonneg_left hlog hl).trans (by
        rw [← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right hlo (by positivity))
    _ = (F (n+1) - F n) / ((n:ℝ)+3) := by
      simp only [shiftedMean, Nat.cast_add, Nat.cast_one, show (n:ℝ)+1+2 = n+3 by ring]
      field_simp
      ring
    _ ≤ _ := hs

theorem log_interval_lower {F w : ℕ → ℝ} {l : ℝ} (hl : 0 ≤ l)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hlo : ∀ k ≥ m, l ≤ shiftedMean F k)
    (hinc : ∀ k ≥ m, 0 ≤ F (k+1) - F k)
    (hw : ∀ k ≥ m, (F (k+1) - F k) * ((k:ℝ)+1-1)/((k:ℝ)+1)^2 ≤ w (k+1)) :
    shiftedMean F n - shiftedMean F m +
      l * (Real.log ((n:ℝ)+3) - Real.log ((m:ℝ)+3)) ≤ ∑ k ∈ Ioc m n, w k := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have step := log_interval_step hl (hm.trans h) (hlo n h) (hinc n h) (hw n h)
    rw [sum_Ioc_succ_top h, Nat.cast_succ]
    linarith only [step, ih]

private theorem shifted_floor_log {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.log (((⌊a*x⌋₊ : ℝ)+3)/x)) atTop (𝓝 (Real.log a)) := by
  have ht : Tendsto (fun x : ℝ => 3 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := (tendsto_nat_floor_mul_div_atTop ha.le).add ht
  rw [add_zero] at h
  simpa only [add_div, Pi.add_apply] using h.log ha.ne'

/-- No dependence on the number of primes or a rate of convergence in the
mean theorem. The lower endpoint is excluded and the upper endpoint included. -/
theorem log_interval_eventually {F w : ℕ → ℝ} {d a b c : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hab : a < b)
    (h : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 d))
    (hinc : ∀ᶠ k : ℕ in atTop, 0 ≤ F (k+1) - F k)
    (hw : ∀ᶠ k : ℕ in atTop, (F (k+1) - F k) * ((k:ℝ)+1-1)/((k:ℝ)+1)^2 ≤ w (k+1))
    (hc : c < d * (Real.log b - Real.log a)) :
    ∀ᶠ x : ℝ in atTop, c < ∑ k ∈ Ioc ⌊a*x⌋₊ ⌊b*x⌋₊, w k := by
  have hb := ha.trans hab
  have hL : 0 < Real.log b - Real.log a := sub_pos.mpr (Real.log_lt_log ha hab)
  obtain ⟨l,hl,hld⟩ := exists_between (max_lt hd ((div_lt_iff₀ hL).mpr hc))
  obtain ⟨hl0,hlc⟩ := max_lt_iff.mp hl
  have hc' := (div_lt_iff₀ hL).mp hlc
  have hF := shiftedMean_limit h
  have ta : Tendsto (fun x : ℝ => ⌊a*x⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop ha)
  have tb : Tendsto (fun x : ℝ => ⌊b*x⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hb)
  have hlim := ((hF.comp tb).sub (hF.comp ta)).add
    (((shifted_floor_log hb).sub (shifted_floor_log ha)).const_mul l)
  rw [sub_self, zero_add] at hlim
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((hF.eventually (lt_mem_nhds hld)).and hinc).and hw)
  filter_upwards [hlim.eventually (lt_mem_nhds hc'), ta.eventually (eventually_ge_atTop N),
    ta.eventually (eventually_ge_atTop 1), eventually_gt_atTop (0:ℝ)] with x hx hn hm hp
  have hmn : ⌊a*x⌋₊ ≤ ⌊b*x⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right hab.le hp.le)
  refine lt_of_lt_of_le ?_ (log_interval_lower (F := F) hl0.le hm hmn
    (fun k hk => (hN k (hn.trans hk)).1.1.le)
    (fun k hk => (hN k (hn.trans hk)).1.2)
    (fun k hk => (hN k (hn.trans hk)).2))
  simp only [Function.comp_apply] at hx
  rw [Real.log_div (by positivity) hp.ne', Real.log_div (by positivity) hp.ne',
    sub_sub_sub_cancel_right] at hx
  exact hx

end FormalDerivativeElementary
