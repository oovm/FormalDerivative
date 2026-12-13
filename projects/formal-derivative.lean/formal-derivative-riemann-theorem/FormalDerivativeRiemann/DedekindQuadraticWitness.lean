import FormalDerivativeRiemann.DedekindAvoidQuadratic
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# 在真正的二次数域整数环中实现共同的无根条件
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem quadratic_integral_witness {d : ℕ} (hd : 0 < d) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ ∃ α : 𝓞 K, α - α^2 = d := by
  have hq : (1:ℚ) ≤ d := by exact_mod_cast hd
  let _ : Fact (∀ x : ℚ, x ^ 2 ≠ -(d:ℚ) + 1*x) := ⟨by
    intro x hx
    nlinarith [sq_nonneg (2*x-1)]⟩
  let K := QuadraticAlgebra ℚ (-(d:ℚ)) 1
  let _ : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let w : K := QuadraticAlgebra.omega
  have hw : w ^ 2 = w - d := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_neg, map_natCast, map_one, one_mul]
    exact neg_add_eq_sub _ _
  have hi : IsIntegral ℤ w := by
    refine ⟨X^2 - (X - C (d:ℤ)),monic_X_pow_sub ?_,?_⟩
    · rw [degree_X_sub_C]
      norm_num
    · simp [hw]
  refine ⟨K,inferInstance,inferInstance,QuadraticAlgebra.finrank_eq_two _ _,⟨w,hi⟩,?_⟩
  apply NumberField.RingOfIntegers.ext
  change w - w^2 = ((d : 𝓞 K) : K)
  rw [hw, sub_sub_cancel]
  exact (map_natCast (algebraMap (𝓞 K) K) d).symm

theorem quadratic_miss_no_reduction {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} {d p : ℕ} (he : α - α^2 = d)
    (hm : ∀ x : ZMod p, x - x^2 ≠ d) : IsEmpty (𝓞 K →+* ZMod p) := by
  refine ⟨fun f => hm (f α) ?_⟩
  rw [← map_pow, ← map_sub, he, map_natCast]

theorem exists_quadratic_no_reductions (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ ∀ p ∈ S, IsEmpty (𝓞 K →+* ZMod p) := by
  obtain ⟨d,hd,_,hm⟩ := exists_simultaneous_quadratic_miss S hS
  obtain ⟨K,hK,hN,h₂,α,hα⟩ := quadratic_integral_witness hd
  exact ⟨K,hK,hN,h₂,fun p hp => quadratic_miss_no_reduction hα (hm p hp)⟩

end FormalDerivativeRiemann.Dedekind
