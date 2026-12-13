import FormalDerivativeRiemann.DedekindLargePrimeBlock

/-! The logarithmic derivative pays for the short cofactor end.
No distribution estimate for a selected subset of primes is needed. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField ArithmeticFunction Finset Complex Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem prime_count_log {p : ℕ} (hp : p.Prime) :
    Real.log p * ‖normCount K p‖ = ‖normMangoldt K p‖ := by
  have h1 : normMangoldt K 1 = 0 := norm_le_zero_iff.mp (by
    simpa using normMangoldt_le_vonMangoldt K 1)
  have h := split_prime_fiber hp (show ¬p ∣ 1 from hp.not_dvd_one)
    (fun i j => normMangoldt K i * normCount K j)
  rw [mul_one,normMangoldt_divisor_sum] at h
  have he : Complex.log p * normCount K p = normMangoldt K p := by
    simpa [h1,normCount_one] using h
  rw [← he,norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_log (Nat.cast_nonneg _),
    Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))]

theorem largePrime_cost {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ N.sqrt < p ∧ p ≤ N) →
      ∑ p ∈ P, ‖normCount K p‖ ≤ ε * N := by
  have hroot : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b*b)] with n hn using Nat.le_sqrt.mpr hn
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hroot
  have hlim := (primePower_mean K).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop (2/ε)),
    hlim.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),eventually_ge_atTop 1]
    with N hN hsum h1
  intro P hP
  change 2/ε ≤ Real.log N.sqrt at hN
  simp only [Function.comp_apply,Nat.floor_natCast] at hsum
  have hpN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from h1)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2/ε)
  calc
    _ ≤ ∑ p ∈ P, ‖normMangoldt K p‖ := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [← prime_count_log K (hP p hp).1]
      exact mul_le_mul_of_nonneg_right (hN.trans (Real.log_le_log
        (by exact_mod_cast (show 0 < N.sqrt from Nat.le_sqrt.mpr (by simpa using h1)) : (0:ℝ) < N.sqrt)
        (Nat.cast_le.mpr (hP p hp).2.1.le))) (norm_nonneg _)
    _ ≤ ∑ k ∈ Icc 0 N, ‖normMangoldt K k‖ := sum_le_sum_of_subset_of_nonneg
      (fun p hp => mem_Icc.mpr ⟨Nat.zero_le _,(hP p hp).2.2⟩) (fun _ _ _ => norm_nonneg _)
    _ ≤ 2 * N := ((div_lt_iff₀ hpN).mp hsum).le
    _ = _ := by field_simp

end FormalDerivativeRiemann.Dedekind
