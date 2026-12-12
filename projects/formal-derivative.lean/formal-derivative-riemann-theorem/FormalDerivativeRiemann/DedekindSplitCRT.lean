import FormalDerivativeRiemann.DedekindSplitDiagonal

/-!
# 两个不同有理素数的联合读数等于模其乘积的整数环映射计数
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

/-- 按有序素数对求和，两个素数均不超过 n，不将乘积另截到 n。 -/
noncomputable def splitCRT (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, ∑ q ∈ (Nat.primesLE n).erase p,
    (reductionCount K (p*q) : ℝ) * Real.log p * Real.log q

noncomputable def centeredCRT (n : ℕ) : ℝ :=
  splitCRT K n - 2 * n * splitTheta K n + (n : ℝ)^2

theorem splitCRT_local {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (reductionCount K (p*q) : ℝ) * Real.log p * Real.log q =
      splitWeight K p * splitWeight K q := by
  rw [reductionCount_two_primes K hp hq hne, Nat.cast_mul, splitWeight, splitWeight]
  ring

theorem splitCRT_add_diagonal (n : ℕ) :
    splitCRT K n + splitDiagonal K n = (splitTheta K n)^2 := by
  rw [splitCRT, splitDiagonal, splitTheta, sq, Finset.sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have he := Finset.sum_erase_add (Nat.primesLE n)
    (fun q => splitWeight K p * splitWeight K q) hp
  rw [Finset.mul_sum, ← he, sq]
  refine congrArg (fun v => v + splitWeight K p * splitWeight K p) ?_
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hne,hq'⟩ := mem_erase.mp hq
  exact splitCRT_local K (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hq').2 hne.symm

theorem centeredCRT_identity (n : ℕ) :
    centeredCRT K n + splitDiagonal K n = ‖degreeOneError K n‖^2 := by
  rw [degreeOneError_real, Complex.norm_real, Real.norm_eq_abs, sq_abs, centeredCRT]
  linarith only [splitCRT_add_diagonal K n]

end FormalDerivativeRiemann.Dedekind
