import FormalDerivativeRiemann.DedekindHarmonicReturn

/-! For fixed m and d the degree-one prime theorem evaluates a complete interval of the large-prime sum. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

def cofactorPrimes (N d m : ℕ) := Nat.primesLE (N/m) \ Nat.primesLE (N/d)

theorem cofactorPrimes_mem {N d m p : ℕ} :
    p ∈ cofactorPrimes N d m ↔ p.Prime ∧ N/d < p ∧ p ≤ N/m := by
  rw [cofactorPrimes,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,lt_of_not_ge fun he => h.2 ⟨he,h.1.2⟩,h.1.1⟩,
    fun h => ⟨⟨h.2.2,h.1⟩,fun he => h.2.1.not_ge he.1⟩⟩

theorem cofactorPrimes_large {N d m p : ℕ} (hd : 0 < d) (hN : d*d ≤ N)
    (hp : p ∈ cofactorPrimes N d m) : p.Prime ∧ N.sqrt < p ∧ p ≤ N := by
  obtain ⟨hpr,hlo,hhi⟩ := cofactorPrimes_mem.mp hp
  have hs := Nat.le_sqrt.mpr hN
  have hu : N.sqrt ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr
    ((Nat.mul_le_mul_left _ hs).trans (Nat.sqrt_le N))
  exact ⟨hpr,hu.trans_lt hlo,hhi.trans (Nat.div_le_self _ _)⟩

theorem splitTheta_scale {m : ℕ} (hm : 0 < m) :
    Tendsto (fun N : ℕ => splitTheta K (N/m) / (N:ℝ)) atTop (𝓝 (1/(m:ℝ))) := by
  have ht := Nat.tendsto_div_const_atTop hm.ne'
  have hr := ((tendsto_mod_div_atTop_nhds_zero_nat hm).const_sub 1).div_const (m:ℝ)
  have h := ((splitTheta_mean K).comp ht).mul hr
  rw [sub_zero,one_mul] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n hn hn'
  change 0 < n/m at hn
  have he : ((n%m:ℕ):ℝ) + (m:ℝ) * ((n/m:ℕ):ℝ) = n := by exact_mod_cast Nat.mod_add_div n m
  simp only [Function.comp_apply]
  have hpos : 0 < ((n/m:ℕ):ℝ) := by exact_mod_cast hn
  rw [show 1 - ((n%m:ℕ):ℝ) / n = (m:ℝ) * ((n/m:ℕ):ℝ) / n by
    field_simp
    linarith only [he]]
  field_simp

theorem cofactorPrimes_log {N d m : ℕ} (hm : 0 < m) (hle : m ≤ d) :
    ∑ p ∈ cofactorPrimes N d m, Real.log p * ‖normCount K p‖ =
      splitTheta K (N/m) - splitTheta K (N/d) := by
  have hsub : Nat.primesLE (N/d) ⊆ Nat.primesLE (N/m) := by
    intro p hp
    obtain ⟨hle',hpr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle'.trans (Nat.div_le_div_left hle hm),hpr⟩
  rw [splitTheta,splitTheta,← sum_sdiff_eq_sub hsub]
  refine sum_congr rfl fun p hp => ?_
  have h := (cofactorPrimes_mem.mp hp).1
  rw [prime_count_log K h,normMangoldt_at_prime K h]
  rfl

end FormalDerivativeRiemann.Dedekind
