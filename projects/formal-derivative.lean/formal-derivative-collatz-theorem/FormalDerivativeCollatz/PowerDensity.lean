import FormalDerivativeCollatz.PowerMiss
import FormalDerivativeCollatz.DyadicLift
import FormalDerivativeCollatz.DyadicDensity

/-! The global bound transfers to a sparse sample only after establishing
a lower bound for the sample itself. All limits use arbitrary cutoffs. -/

namespace FormalDerivativeCollatz

open Finset Real Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 950000

theorem dyadic_sample_lift_count (s N : ℕ) (hN : 2^(s+1+Nat.log 2 (s+1)+2) ≤ N) :
    2^s ≤ (dyadicSample N).card := by
  classical
  have hh (i : ℕ) (hi : i ∈ range (2^s)) :
      ∃ n ∈ dyadicSample N, n % 2^(s+1) = 2*i+1 := by
    have hd : 2*i+1 < 2^(s+1) := by
      have := mem_range.mp hi
      rw [pow_succ]
      omega
    obtain ⟨n,hs,he,_,hu⟩ := dyadic_section_residue (Nat.succ_pos _) hd ⟨i,rfl⟩
    refine ⟨n,mem_filter.mpr ⟨mem_range.mpr (hu.trans_le hN),hs⟩,?_⟩
    exact Eq.trans he (Nat.mod_eq_of_lt hd)
  choose! f hf hg using hh
  rw [← card_range (2^s)]
  apply card_le_card_of_injOn f (fun i hi => hf i hi)
  intro i hi j hj he
  have h := hg i hi
  rw [he,hg j hj] at h
  omega

theorem dyadic_sample_lower {N : ℕ} (hN : 2^8 ≤ N) :
    2^(Nat.log 2 N+1) ≤ 16*(Nat.log 2 N+1)*(dyadicSample N).card := by
  let k := Nat.log 2 N+1
  have hk : 9 ≤ k := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) hN)
  have hlog : Nat.log 2 k+4 ≤ k := by
    have aux (u : ℕ) (hu : 9 ≤ u) : u < 2^(u-3) := by
      induction u,hu using Nat.le_induction with
      | base => decide
      | succ u hu ih =>
        rw [show u+1-3 = u-3+1 by omega,pow_succ]
        omega
    have := Nat.log_lt_of_lt_pow (by omega : k ≠ 0) (aux k hk)
    omega
  let s := k-Nat.log 2 k-4
  have he : k = s+Nat.log 2 k+4 := by unfold s; omega
  have hl : Nat.log 2 (s+1) ≤ Nat.log 2 k := Nat.log_mono_right (by omega)
  have hsize : 2^(s+1+Nat.log 2 (s+1)+2) ≤ N := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans
      (Nat.pow_log_le_self 2 (show N ≠ 0 by omega))
    have hk' : k = Nat.log 2 N + 1 := rfl
    omega
  have hb := dyadic_sample_lift_count s N hsize
  calc
    2^k = 16*2^(Nat.log 2 k)*2^s := by
      conv_lhs => rw [he,pow_add,pow_add]
      ring
    _ ≤ 16*k*(dyadicSample N).card :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))) hb

theorem power_miss_relative {θ : ℝ} (hθ : log 3/log 4 < θ)
    (P : ℕ → Prop) (A : ℕ → ℕ)
    (hA : ∀ᶠ N in atTop, 2^(Nat.log 2 N+1) ≤ 16*(Nat.log 2 N+1)*A N) :
    Tendsto (fun N => ((powerMisses P θ N).card:ℝ)/A N) atTop (𝓝 0) := by
  obtain ⟨ρ,hp,hu,K,hK⟩ := power_miss_bound hθ
  have hg : Tendsto (fun N : ℕ => Nat.log 2 N+1) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2^k)] with N hN
    exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hN).trans (Nat.le_succ _)
  have ht := ((tendsto_self_mul_const_pow_of_lt_one hp.le hu).comp hg).const_mul (32:ℝ)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun N => by positivity) ?_
  filter_upwards [hA,hg.eventually_ge_atTop K] with N ha hk
  let k := Nat.log 2 N+1
  have hn : 0 < A N := Nat.pos_of_ne_zero (by
    intro h
    rw [h,mul_zero] at ha
    exact (Nat.two_pow_pos _).not_ge ha)
  have he : (2:ℝ)^k ≤ 16*(k:ℝ)*A N := by exact_mod_cast ha
  have hb := hK k hk N (Nat.lt_pow_succ_log_self (by decide) N).le P
  change _ / (A N:ℝ) ≤ 32*((k:ℝ)*ρ^k)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < A N)]
  have hw := mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ ρ^k)
  exact hb.trans (by linarith only [hw])

theorem korec_natural_density {θ : ℝ} (hθ : log 3/log 4 < θ) :
    Tendsto (fun N : ℕ => ((powerMisses (fun _ => True) θ N).card:ℝ)/N)
      atTop (𝓝 0) := by
  apply power_miss_relative hθ (fun _ => True) id
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [pow_succ',id_eq]
  exact Nat.mul_le_mul (by omega) (Nat.pow_log_le_self 2 hN.ne')

theorem korec_dyadic_relative_density {θ : ℝ} (hθ : log 3/log 4 < θ) :
    Tendsto (fun N : ℕ => ((powerMisses DyadicSection θ N).card:ℝ)/(dyadicSample N).card)
      atTop (𝓝 0) := by
  apply power_miss_relative hθ DyadicSection (fun N => (dyadicSample N).card)
  exact (eventually_ge_atTop (2^8)).mono fun _ hN => dyadic_sample_lower hN

end FormalDerivativeCollatz
