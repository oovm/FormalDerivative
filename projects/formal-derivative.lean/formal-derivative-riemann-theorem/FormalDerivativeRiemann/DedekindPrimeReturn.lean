import FormalDerivativeRiemann.DedekindCofactorBalance

/-! Return the signed coefficient estimate to a complete interval of the original convolution. Multiplication on these prime-cofactor pairs is injective. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem cofactorBalance_rows {N d : ℕ} (hd : 0 < d) :
    (cofactorBalance K N d : ℂ) =
      ∑ p ∈ cofactorPrimes N d 1, normCount K p * inversePartial K (N/p) := by
  have he (m : ℕ) (hm : 0 < m) :
      cofactorPrimes N d m = {p ∈ cofactorPrimes N d 1 | m ≤ N/p} := by
    ext p
    rw [mem_filter,cofactorPrimes_mem,cofactorPrimes_mem,Nat.div_one]
    constructor
    · rintro ⟨hp,hl,hu⟩
      refine ⟨⟨hp,hl,hu.trans (Nat.div_le_self _ _)⟩,?_⟩
      rwa [Nat.le_div_iff_mul_le hp.pos,mul_comm,← Nat.le_div_iff_mul_le hm]
    · rintro ⟨⟨hp,hl,_⟩,hu⟩
      refine ⟨hp,hl,?_⟩
      rwa [Nat.le_div_iff_mul_le hm,mul_comm,← Nat.le_div_iff_mul_le hp.pos]
  have hterm (m : ℕ) (hm : m ∈ Icc 1 d) :
      ((cofactorMass K N d m * (normInverse K m).re : ℝ) : ℂ) =
        ∑ p ∈ cofactorPrimes N d 1, if m ≤ N/p then normCount K p * normInverse K m else 0 := by
    rw [← sum_filter,← he m (mem_Icc.mp hm).1,cofactorMass,ofReal_mul,ofReal_sum,
      normInverse_real,Finset.sum_mul]
    exact sum_congr rfl fun p _ => by rw [normCount_real]
  rw [cofactorBalance,ofReal_sum,sum_congr rfl hterm,Finset.sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpr,hl,_⟩ := cofactorPrimes_mem.mp hp
  have hlt := (Nat.div_lt_iff_lt_mul hd).mp hl
  rw [mul_comm] at hlt
  have hu := (Nat.div_lt_iff_lt_mul hpr.pos).mpr hlt
  have hs : {m ∈ Icc 1 d | m ≤ N/p} = Icc 1 (N/p) := by
    ext m
    simp only [mem_filter,mem_Icc]
    omega
  rw [← sum_filter,hs,inversePartial,Finset.mul_sum]

def cofactorNorms (N d : ℕ) : Finset ℕ :=
  (largePrimePairs N (cofactorPrimes N d 1)).image (fun x => x.1*x.2)

theorem cofactorBalance_original {N d : ℕ} (hd : 0 < d) (hN : d*d ≤ N) :
    ∑ k ∈ cofactorNorms N d, (inversePrefix K N.sqrt *
      (inversePrefix K N.sqrt * normCount K)) k = (cofactorBalance K N d : ℂ) := by
  have hp : ∀ p ∈ cofactorPrimes N d 1, p.Prime ∧ N.sqrt < p :=
    fun p h => ⟨(cofactorPrimes_mem.mp h).1,(cofactorPrimes_large hd hN h).2.1⟩
  rw [cofactorNorms,sum_image (largePrime_injective hp),largePrime_signed K hp,
    cofactorBalance_rows K hd]

theorem cofactorNorms_return {ε : ℝ} (he : 0 < ε) :
    ∃ᶠ d : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      Real.log N * ‖∑ k ∈ cofactorNorms N d, (inversePrefix K N.sqrt *
        (inversePrefix K N.sqrt * normCount K)) k‖ < ε * N := by
  refine ((cofactorBalance_small K he).and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro d ⟨h,hd⟩
  filter_upwards [h,eventually_ge_atTop (d*d),eventually_gt_atTop 0] with N hε hN hn
  rw [cofactorBalance_original K hd hN,norm_real,Real.norm_eq_abs]
  rw [abs_div,abs_mul,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (N:ℝ))),
    abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)] at hε
  exact (div_lt_iff₀ (by positivity : (0:ℝ) < N)).mp hε

end FormalDerivativeRiemann.Dedekind
