import FormalDerivativeRiemann.DedekindResidueDegreeBound

/-!
# 一次素理想的实际重数和有理素数上的加权误差
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Ideal Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def linearPrimes (p : ℕ) : Finset (PrimeIdeal K) :=
  (degreeOneCut K p).filter fun P => rationalBase P = p

noncomputable def linearMultiplicity (p : ℕ) : ℕ := (linearPrimes K p).card

theorem degreeOne_norm {n : ℕ} {P : PrimeIdeal K} (h : P ∈ degreeOneCut K n) :
    absNorm P.val = rationalBase P := by
  rw [← rationalBase_pow P, (mem_filter.mp h).2, pow_one]

theorem mem_linearPrimes (p : ℕ) (P : PrimeIdeal K) :
    P ∈ linearPrimes K p ↔ P.val.inertiaDeg ℤ = 1 ∧ rationalBase P = p := by
  refine ⟨fun h => ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩, ?_⟩
  rintro ⟨hf,hp⟩
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨(mem_primeCut K P p).mpr ?_,hf⟩,hp⟩
  rw [← rationalBase_pow P, hf, pow_one, hp]

theorem linearMultiplicity_le {p : ℕ} (hp : p.Prime) :
    linearMultiplicity K p ≤ Module.finrank ℚ K := by
  calc
    linearMultiplicity K p = ∑ P ∈ linearPrimes K p, P.val.inertiaDeg ℤ := by
      rw [linearMultiplicity, card_eq_sum_ones]
      exact sum_congr rfl fun P hP => ((mem_linearPrimes K p P).mp hP).1.symm
    _ ≤ _ := degree_mass_le _ hp (fun P hP => ((mem_linearPrimes K p P).mp hP).2)

theorem linearPrimes_fiber {p n : ℕ} (hp : p ≤ n) :
    ((degreeOneCut K n).filter fun P => rationalBase P = p) = linearPrimes K p := by
  ext P
  rw [mem_linearPrimes, mem_filter]
  refine ⟨fun h => ⟨(mem_filter.mp h.1).2,h.2⟩, ?_⟩
  rintro ⟨hf,hq⟩
  exact ⟨mem_filter.mpr ⟨(mem_primeCut K P n).mpr (by
    rw [← rationalBase_pow P, hf, pow_one, hq]; exact hp),hf⟩,hq⟩

theorem degreeOneError_rational_sum (n : ℕ) :
    degreeOneError K n =
      (∑ p ∈ Nat.primesLE n, (linearMultiplicity K p : ℂ) * Complex.log p) - n := by
  have hmap (P : PrimeIdeal K) (hP : P ∈ degreeOneCut K n) : rationalBase P ∈ Nat.primesLE n := by
    rw [Nat.mem_primesLE]
    exact ⟨(degreeOne_norm K hP).symm.le.trans
      ((mem_primeCut K P n).mp (mem_filter.mp hP).1), rationalBase_prime P⟩
  rw [degreeOneError, ← sum_fiberwise_of_maps_to (g := rationalBase) hmap]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [linearPrimes_fiber K (Nat.mem_primesLE.mp hp).1]
  have he : ∀ P ∈ linearPrimes K p, absNorm P.val = p := by
    intro P hP
    exact (degreeOne_norm K (mem_filter.mp hP).1).trans (mem_filter.mp hP).2
  rw [sum_congr rfl (show ∀ P ∈ linearPrimes K p,
      Complex.log (absNorm P.val) = Complex.log p from fun P hP => by rw [he P hP]),
    sum_const, nsmul_eq_mul, linearMultiplicity]

noncomputable def splitBias (n : ℕ) : ℂ :=
  ∑ p ∈ Nat.primesLE n, ((linearMultiplicity K p : ℂ) - 1) * Complex.log p

theorem degreeOneError_decompose (n : ℕ) :
    degreeOneError K n = splitBias K n + ((Chebyshev.theta n : ℂ) - n) := by
  rw [degreeOneError_rational_sum, splitBias, Chebyshev.theta_eq_sum_primesLE_log, Complex.ofReal_sum]
  have he (p : ℕ) : (Real.log p : ℂ) = Complex.log p := by
    rw [Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast]
  simp_rw [he, sub_mul, one_mul]
  rw [sum_sub_distrib]
  ring

end FormalDerivativeRiemann.Dedekind
