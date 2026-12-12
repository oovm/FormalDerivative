import FormalDerivativeRiemann.DedekindVectorReadout
import Mathlib.Algebra.BigOperators.Associated

/-!
# 每个整向量携带的全部素数权重有统一上界
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] (b : Basis ι ℤ (𝓞 K))

theorem vectorPrimes_product_dvd (hd : 1 < finrank ℚ K) (v : ι → ℤ) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, (∏ p ∈ vectorPrimes b n v, p) ∣ D := by
  obtain ⟨d,hd',h⟩ := fixed_vector_divisor b hd v
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd', fun n => ?_⟩
  refine Finset.prod_primes_dvd _ (fun p hp =>
    (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.prime) ?_
  intro p hp
  have hu := Int.natAbs_dvd_natAbs.mpr (h p (mem_filter.mp hp).2.2)
  rwa [Int.natAbs_natCast] at hu

theorem vectorPrimes_log_bound (hd : 1 < finrank ℚ K) (v : ι → ℤ) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ,
      (∑ p ∈ vectorPrimes b n v, Real.log p) ≤ Real.log D := by
  obtain ⟨D,hD,h⟩ := vectorPrimes_product_dvd b hd v
  refine ⟨D,hD,fun n => ?_⟩
  have hp (p : ℕ) (hP : p ∈ vectorPrimes b n v) : 0 < (p : ℝ) :=
    Nat.cast_pos.mpr (Nat.mem_primesLE.mp (mem_filter.mp hP).1).2.pos
  rw [← Real.log_prod (fun p hP => (hp p hP).ne')]
  apply Real.log_le_log (Finset.prod_pos hp)
  rw [← Nat.cast_prod]
  exact Nat.cast_le.mpr (Nat.le_of_dvd hD (h n))

theorem vectorPrimes_stabilize (hd : 1 < finrank ℚ K) (S : Finset (ι → ℤ)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ v ∈ S, vectorPrimes b n v = vectorPrimes b N v := by
  choose D hD h using vectorPrimes_product_dvd b hd
  refine ⟨S.sup D, fun n hn v hv => ?_⟩
  ext p
  simp only [vectorPrimes, mem_filter, Nat.mem_primesLE]
  refine ⟨fun hP => ⟨⟨?_,hP.1.2⟩,hP.2⟩, fun hP =>
    ⟨⟨hP.1.1.trans hn,hP.1.2⟩,hP.2⟩⟩
  have hm : p ∈ vectorPrimes b n v :=
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr hP.1,hP.2⟩
  have hdvd : p ∣ D v := (dvd_prod_of_mem (fun i : ℕ => i) hm).trans (h v n)
  exact (Nat.le_of_dvd (hD v) hdvd).trans (Finset.le_sup hv)

end FormalDerivativeRiemann.Dedekind
