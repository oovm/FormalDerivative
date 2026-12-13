import FormalDerivativeRiemann.DedekindValueFactors

/-!
# 有限窗口的加性读数与原始整数样本的精确关系
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def sampleWeight (c : ℝ) (n p : ℕ) : ℝ :=
  (p:ℝ) / ((sampleLength c n:ℝ)+p) * (Real.log p)^(n+1) / (p:ℝ)^c

noncomputable def blockHit (P : ℤ[X]) (S : Finset ℕ) (w : ℕ → ℝ) (N t : ℕ) : ℝ :=
  ∑ k ∈ range N, firstHit S w (P.eval ((t+k:ℕ):ℤ))

theorem valueWindow_eq_blockHit (P : ℤ[X]) (c : ℝ) (n : ℕ) :
    valueWindow P c n = blockHit P (momentWindow c n) (sampleWeight c n) (sampleLength c n) 0 := by
  simpa only [blockHit,zero_add,firstHit,sampleWeight] using valueWindow_swap P c n

/-- 非零取值读全重数；零值只计一次整窗，不能套用零的形式分解。 -/
noncomputable def valuationHit (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ) : ℝ :=
  if a = 0 then ∑ p ∈ S with p.Prime, w p
  else ∑ p ∈ a.natAbs.primeFactors with p ∈ S, (a.natAbs.factorization p:ℝ) * w p

theorem valuationHit_eq (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ) :
    valuationHit S w a = firstHit S w a + extraHit S w a := by
  by_cases ha : a = 0
  · simp [ha,valuationHit,firstHit_zero,extraHit]
  have h := value_factor_split S w ha
  rw [← sum_filter_add_sum_filter_not _ (fun p => p ∈ S)] at h
  rw [valuationHit,ite_eq_right ha]
  exact add_right_cancel h

theorem valueWindow_exact (P : ℤ[X]) (c : ℝ) (n : ℕ) :
    valueWindow P c n +
      ∑ k ∈ range (sampleLength c n),
        extraHit (momentWindow c n) (sampleWeight c n) (P.eval (k:ℤ)) =
      ∑ k ∈ range (sampleLength c n),
        valuationHit (momentWindow c n) (sampleWeight c n) (P.eval (k:ℤ)) := by
  simp only [valueWindow_eq_blockHit,blockHit,zero_add,valuationHit_eq,sum_add_distrib]

theorem value_log_with_zero (S : Finset ℕ) (a : ℤ) :
    (if a = 0 then ∑ p ∈ S with p.Prime, Real.log p else Real.log a.natAbs) =
      valuationHit S (fun p => Real.log p) a + outsideHit S (fun p => Real.log p) a := by
  by_cases ha : a = 0
  · simp [ha,valuationHit,outsideHit]
  rw [ite_eq_right ha,valuationHit_eq,value_log_split S ha]

end FormalDerivativeRiemann.Dedekind
