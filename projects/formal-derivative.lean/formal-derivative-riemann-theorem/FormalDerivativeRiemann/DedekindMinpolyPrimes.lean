import FormalDerivativeRiemann.DedekindVectorBudget

/-!
# 用单个代数整数的最小多项式同时约束一批素数
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Module Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type*} [Field K]

theorem exists_noninteger [NumberField K] (hd : 1 < finrank ℚ K) :
    ∃ α : 𝓞 K, α ∉ (algebraMap ℤ (𝓞 K)).range := by
  by_contra! h
  have hb : Function.Bijective (algebraMap ℤ (𝓞 K)) :=
    ⟨FaithfulSMul.algebraMap_injective _ _, fun x => h x⟩
  exact no_integral_reduction hd (RingEquiv.ofBijective _ hb).symm.toRingHom

variable (α : 𝓞 K)

theorem minpoly_integer_value_ne_zero (hα : α ∉ (algebraMap ℤ (𝓞 K)).range) (k : ℤ) :
    (minpoly ℤ α).eval k ≠ 0 :=
  (minpoly.irreducible (RingOfIntegers.isIntegral α)).not_isRoot_of_natDegree_ne_one
    (fun h => hα (minpoly.natDegree_eq_one_iff.mp h))

theorem reduction_dvd_minpoly {m : ℕ} (f : 𝓞 K →+* ZMod m) {k : ℤ} (hk : f α = k) :
    (m : ℤ) ∣ (minpoly ℤ α).eval k := by
  have h : (minpoly ℤ α).eval₂ (algebraMap ℤ (𝓞 K)) α = 0 := minpoly.aeval ℤ α
  have he := congrArg f h
  rw [hom_eval₂, hk, eval₂_at_intCast, map_zero] at he
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [RingHom.comp_apply] using he

/-- 只要有一个映射命中，就保留这个素数，之后可以连同它的全部重数一起估计。 -/
noncomputable def hitPrimes (S : Finset ℤ) (n : ℕ) : Finset ℕ :=
  (Nat.primesLE n).filter fun p => ∃ f : 𝓞 K →+* ZMod p, ∃ k ∈ S, f α = k

theorem hitPrimes_prod_dvd (S : Finset ℤ) (n : ℕ) :
    (∏ p ∈ hitPrimes α S n, p) ∣ ∏ k ∈ S, ((minpoly ℤ α).eval k).natAbs := by
  refine Finset.prod_primes_dvd _ (fun _ hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.prime) ?_
  intro p hp
  obtain ⟨f,k,hk,hf⟩ := (mem_filter.mp hp).2
  have h := Int.natAbs_dvd_natAbs.mpr (reduction_dvd_minpoly α f hf)
  rw [Int.natAbs_natCast] at h
  exact h.trans (dvd_prod_of_mem (fun i => ((minpoly ℤ α).eval i).natAbs) hk)

theorem hitPrimes_log_le (hα : α ∉ (algebraMap ℤ (𝓞 K)).range) (S : Finset ℤ) (n : ℕ) :
    (∑ p ∈ hitPrimes α S n, Real.log p) ≤
      ∑ k ∈ S, Real.log ((minpoly ℤ α).eval k).natAbs := by
  have hp (p : ℕ) (h : p ∈ hitPrimes α S n) : 0 < (p : ℝ) :=
    Nat.cast_pos.mpr (Nat.mem_primesLE.mp (mem_filter.mp h).1).2.pos
  have hk (k : ℤ) : 0 < ((minpoly ℤ α).eval k).natAbs :=
    Int.natAbs_pos.mpr (minpoly_integer_value_ne_zero α hα k)
  rw [← Real.log_prod (fun p h => (hp p h).ne'),
      ← Real.log_prod (fun k _ => (Nat.cast_pos.mpr (hk k) : (0:ℝ) < _).ne')]
  apply Real.log_le_log (Finset.prod_pos hp)
  rw [← Nat.cast_prod, ← Nat.cast_prod]
  exact Nat.cast_le.mpr (Nat.le_of_dvd (Finset.prod_pos (fun k _ => hk k))
    (hitPrimes_prod_dvd α S n))

end FormalDerivativeRiemann.Dedekind
