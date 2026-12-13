import FormalDerivativeRiemann.DedekindValuePeriodShift

/-!
# 固定多项式和样本长度，窗口外的对数贡献可以任意大
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem valuationHit_congr {S : Finset ℕ} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : ∀ p ∈ S, Nat.Prime p → a.natAbs.factorization p = b.natAbs.factorization p)
    (w : ℕ → ℝ) : valuationHit S w a = valuationHit S w b := by
  simp only [valuationHit,ite_eq_right ha,ite_eq_right hb]
  apply sum_congr
  · ext p
    rw [mem_filter,mem_filter]
    by_cases hs : p ∈ S
    · by_cases hp : p.Prime
      · have h : ∀ m : ℕ, p ∈ m.primeFactors ↔ m.factorization p ≠ 0 := by
          intro m
          rw [← Finsupp.mem_support_iff,Nat.support_factorization]
        rw [h,h,he p hs hp]
      · simp [Nat.mem_primeFactors,hp]
    · simp [hs]
  · intro p hp
    rw [he p (mem_filter.mp hp).2 (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)]

theorem blockPeriod_log_growth {P : ℤ[X]} (hd : 0 < P.degree) (S : Finset ℕ) (N k : ℕ) :
    Tendsto (fun t : ℕ =>
      Real.log (P.eval ((blockPeriod P S N * t + k : ℕ):ℤ)).natAbs) atTop atTop := by
  have hi : Tendsto (fun t : ℕ => blockPeriod P S N * t + k) atTop atTop := by
    refine tendsto_atTop_mono (fun t => ?_) tendsto_id
    exact le_trans (Nat.le_mul_of_pos_left t (blockPeriod_pos P S N)) (Nat.le_add_right _ _)
  have ht : Tendsto (fun t : ℕ => ‖((blockPeriod P S N * t + k : ℕ):ℤ)‖) atTop atTop := by
    simp only [Int.norm_natCast]
    exact tendsto_natCast_atTop_atTop.comp hi
  have hn (a : ℤ) : (a.natAbs : ℝ) = ‖a‖ := by
    rw [Int.norm_eq_abs,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  simp only [hn]
  exact Real.tendsto_log_atTop.comp (P.tendsto_norm_atTop hd
    (z := fun t : ℕ => ((blockPeriod P S N * t + k : ℕ):ℤ)) ht)

theorem outsideHit_grows {P : ℤ[X]} (hd : 0 < P.degree) (S : Finset ℕ) (N k : ℕ)
    (hk : k ∈ range N) (ha : P.eval (k:ℤ) ≠ 0) :
    Tendsto (fun t : ℕ => outsideHit S (fun p => Real.log p)
      (P.eval ((blockPeriod P S N * t + k : ℕ):ℤ))) atTop atTop := by
  have ht := blockPeriod_log_growth hd S N k
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (B + valuationHit S (fun p => Real.log p)
      (P.eval (k:ℤ))))] with t h₀ h
  have hb : P.eval ((blockPeriod P S N * t + k : ℕ):ℤ) ≠ 0 := by
    intro he
    rw [he] at h₀
    simp at h₀
  have hv := valuationHit_congr hb ha (fun p hs hp =>
    blockPeriod_factorization P S N t k hk ha hs hp) (fun p => Real.log p)
  have he := value_log_with_zero S (P.eval ((blockPeriod P S N * t + k : ℕ):ℤ))
  rw [ite_eq_right hb,hv] at he
  linarith only [h,he]

end FormalDerivativeRiemann.Dedekind
