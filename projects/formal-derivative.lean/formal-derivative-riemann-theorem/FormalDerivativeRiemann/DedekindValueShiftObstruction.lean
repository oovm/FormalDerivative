import FormalDerivativeRiemann.DedekindExteriorGrowth

/-!
# 同一多项式的整段平移可保留任意一次窗口缺额
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem blockHit_period (P : ℤ[X]) (S : Finset ℕ) (w : ℕ → ℝ) (N t : ℕ) :
    blockHit P S w N (blockPeriod P S N * t) = blockHit P S w N 0 := by
  simp only [blockHit,zero_add]
  exact sum_congr rfl fun k _ => blockPeriod_firstHit P S N t k w

/-- 整个样本共用一个起点，旧值为零的位置也保留所有首次整除。 -/
theorem exists_large_matching_block {P : ℤ[X]} (hd : 0 < P.degree)
    (S : Finset ℕ) (N : ℕ) (B : ℝ) :
    ∃ᶠ b : ℕ in atTop, (∀ w : ℕ → ℝ, blockHit P S w N b = blockHit P S w N 0) ∧
      ∀ k ∈ range N, P.eval ((b+k:ℕ):ℤ) ≠ 0 ∧
        B < Real.log (P.eval ((b+k:ℕ):ℤ)).natAbs ∧
        (P.eval (k:ℤ) ≠ 0 → B < outsideHit S (fun p => Real.log p)
          (P.eval ((b+k:ℕ):ℤ))) := by
  have h : ∀ᶠ t : ℕ in atTop, ∀ k ∈ range N,
      P.eval ((blockPeriod P S N * t+k:ℕ):ℤ) ≠ 0 ∧
      B < Real.log (P.eval ((blockPeriod P S N * t+k:ℕ):ℤ)).natAbs ∧
      (P.eval (k:ℤ) ≠ 0 → B < outsideHit S (fun p => Real.log p)
        (P.eval ((blockPeriod P S N * t+k:ℕ):ℤ))) := by
    refine (eventually_all_finset _).mpr fun k hk => ?_
    have ht := blockPeriod_log_growth hd S N k
    refine Eventually.and ?_ (Eventually.and (ht.eventually (eventually_gt_atTop _)) ?_)
    · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with t h₀
      intro hz
      rw [hz] at h₀
      simp at h₀
    · by_cases ha : P.eval (k:ℤ) ≠ 0
      · exact ((outsideHit_grows hd S N k hk ha).eventually
          (eventually_gt_atTop B)).mono fun _ ht _ => ht
      · exact Eventually.of_forall fun _ he => False.elim (ha he)
  rw [frequently_atTop]
  intro T
  obtain ⟨t,h₁,h₂⟩ := (h.and (eventually_ge_atTop T)).exists
  exact ⟨blockPeriod P S N * t,h₂.trans (Nat.le_mul_of_pos_left _ (blockPeriod_pos P S N)),
    fun w => blockHit_period P S w N t,h₁⟩

/-- 任何指定的总量门槛都不能单靠平移来修补原样本的一个缺额。 -/
theorem valueWindow_shortfall_persists {P : ℤ[X]} (hd : 0 < P.degree)
    {c A : ℝ} {n : ℕ} (h : valueWindow P c n < A) (B : ℝ) :
    ∃ᶠ b : ℕ in atTop,
      blockHit P (momentWindow c n) (sampleWeight c n) (sampleLength c n) b < A ∧
      ∀ k ∈ range (sampleLength c n), P.eval ((b+k:ℕ):ℤ) ≠ 0 ∧
        B < Real.log (P.eval ((b+k:ℕ):ℤ)).natAbs := by
  rw [valueWindow_eq_blockHit] at h
  refine (exists_large_matching_block hd (momentWindow c n) (sampleLength c n) B).mono ?_
  intro b hb
  exact ⟨(hb.1 _).trans_lt h,fun k hk => ⟨(hb.2 k hk).1,(hb.2 k hk).2.1⟩⟩

end FormalDerivativeRiemann.Dedekind
