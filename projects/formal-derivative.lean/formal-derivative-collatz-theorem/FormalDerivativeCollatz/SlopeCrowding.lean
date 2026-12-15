import FormalDerivativeCollatz.LocalSlopeBand
import FormalDerivativeCollatz.CommonStart
import FormalDerivativeCollatz.EscapeCriterion

/-! With one common start the cost per sample in large slope clusters
is unbounded, uniformly in the location of the band and the time span. -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 950000

private theorem crowding_scale {C : ℝ} (hc : 0 < C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ r : ℕ,
      31^r + 5*27^r < n ∧ C*n < (32:ℝ)^r := by
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (217*C) (by norm_num : (1:ℝ) < 32/31)
  refine ⟨7*31^p,fun n hn => ?_⟩
  let r := Nat.log 31 (n/7)
  have h₀ : 0 < (31:ℕ)^p := by positivity
  have h₁ : 31^p ≤ n/7 := by omega
  have h₂ : 31^r ≤ n/7 := Nat.pow_log_le_self 31 (by omega)
  have h₃ : n/7 < 31^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hr : p ≤ r := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 31) h
    omega
  refine ⟨r,?_,?_⟩
  · have := Nat.pow_le_pow_left (by decide : 27 ≤ 31) r
    have : 0 < (31:ℕ)^r := by positivity
    omega
  · have hq := hp.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32/31) hr)
    rw [div_pow,lt_div_iff₀ (by positivity)] at hq
    rw [pow_succ] at h₃
    have hb : (n:ℝ) ≤ 217*31^r := by exact_mod_cast (show n ≤ 217*31^r by omega)
    exact (mul_le_mul_of_nonneg_left hb hc.le).trans_lt (by linarith only [hq])

noncomputable def bandCost (a : ℕ → ℕ) (m L : ℕ) (B W : ℝ) : ℝ :=
  W + B * (∑ j ∈ range L, (prefixSlope a (m+j))⁻¹) / 3

theorem commonStart_band_cost {a : ℕ → ℕ} {n : ℕ} (ha : ∀ i, 0 < a i)
    (hc : CommonStart a n) (hs : Summable (fun i => (prefixSlope a i)⁻¹))
    {K : ℝ} (hk : 0 < K) :
    ∃ N : ℕ, ∀ (s : Finset ℕ) (m L : ℕ) (B W : ℝ), N ≤ s.card → 0 ≤ B → 0 ≤ W →
      (∀ i ∈ s, m ≤ i ∧ i ≤ m+L) →
      (∀ i ∈ s, B ≤ prefixSlope a i ∧ prefixSlope a i ≤ B+W) →
      K*s.card < bandCost a m L B W := by
  obtain ⟨x,rfl,h,ho⟩ := (commonStart_iff_orbit ha n).mp hc
  have hi := (injective_iff_inverse_slope_summable h ho).mpr hs
  let C := (x 0:ℝ)*Real.exp 992
  have hn : 0 ≤ C := by unfold C; positivity
  obtain ⟨N,hN⟩ := crowding_scale (show 0 < (1+C)*K by positivity)
  refine ⟨N,fun s m L B W hn' hb hw ht hd => ?_⟩
  obtain ⟨r,hr,hu⟩ := hN s.card hn'
  by_contra! hle
  apply hr.not_ge
  refine local_slope_count h ho hi hb hw ht hd ?_
  have he : (x (m+L) : ℝ) / prefixSlope a (m+L) - (x m : ℝ) / prefixSlope a m =
      (∑ j ∈ range L, (prefixSlope a (m+j))⁻¹) / 3 := by
    rw [normalized_prefix h,normalized_prefix h m,sum_range_add]; ring
  rw [he]
  have hy : (x (m+L) : ℝ) / prefixSlope a (m+L) ≤ C := normalized_uniform h ho hi _
  have hp : 0 ≤ ∑ j ∈ range L, (prefixSlope a (m+j))⁻¹ :=
    sum_nonneg fun j _ => (inv_pos.mpr (prefixSlope_pos _ _)).le
  have ht' := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1+C by positivity)
  unfold bandCost at ht'
  linarith only [ht',hu,hw,mul_le_mul_of_nonneg_left hy hw,
    mul_nonneg hn (mul_nonneg hb hp)]

end FormalDerivativeCollatz
