import FormalDerivativeCollatz.CoupledWindows

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

def localLoss (k n L : ℕ) : ℝ :=
  blockSum (fun y => failure k n y 0 0) n L

def AllScales (k H : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  ∀ l : ℕ, 0 < l → l ≤ H → localLoss k n l ≤ δ*l

theorem failure_nonneg (k x y : ℕ) : 0 ≤ failure k x y 0 0 := by
  unfold failure; split <;> norm_num

theorem failure_triangle (k x y z : ℕ) :
    failure k x y 0 0 ≤ failure k x z 0 0 + failure k y z 0 0 := by
  unfold failure
  split_ifs <;> first | norm_num; done | grind

theorem localLoss_nonneg (k n L : ℕ) : 0 ≤ localLoss k n L :=
  by unfold localLoss blockSum; exact sum_nonneg fun _ _ => failure_nonneg _ _ _

/-- Compare the two labels on a common overlap of length H. -/
theorem overlap_loss (k n H t : ℕ) (ht : t ≤ H) :
    H * failure k n (n+t) 0 0 ≤ localLoss k n (2*H) + localLoss k (n+t) (2*H) := by
  have h := sum_le_sum (s := range H) (fun i _ => failure_triangle k n (n+t) (n+t+i))
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at h
  refine h.trans (add_le_add ?_ ?_)
  · have h₁ := block_mono (failure_nonneg k n) n (show t+H ≤ 2*H by omega)
    rw [block_add] at h₁
    exact (le_add_of_nonneg_left (localLoss_nonneg k n t)).trans h₁
  · exact block_mono (failure_nonneg k (n+t)) _ (by omega)

theorem adaptive_loss (k H a N : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (δ*H) * misses (AllScales k H δ) a N ≤
      2 * blockSum (fun n => localLoss k n (2*H)) a (N+H) := by
  let w := fun n => localLoss k n (2*H)
  have hw (n : ℕ) : 0 ≤ w n := localLoss_nonneg _ _ _
  have claim (n : ℕ) (hn : ¬ AllScales k H δ n) :
      ∃ l : ℕ, 0 < l ∧ l ≤ H ∧ δ*H/2*l ≤ blockSum w n l := by
    unfold AllScales at hn
    push Not at hn
    obtain ⟨l,hl,hH,hb⟩ := hn
    by_cases hc : δ*H/2 ≤ w n
    · exact ⟨1,by omega,by omega,by simpa [blockSum] using hc⟩
    refine ⟨l,hl,hH,?_⟩
    have he := sum_le_sum (s := range l) (fun t ht =>
      overlap_loss k n H t ((mem_range.mp ht).le.trans hH))
    rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at he
    change (H:ℝ) * localLoss k n l ≤ (l:ℝ) * w n + blockSum w n l at he
    linarith only [he,mul_le_mul_of_nonneg_left hb.le (Nat.cast_nonneg H : (0:ℝ) ≤ H),
      mul_le_mul_of_nonneg_left (lt_of_not_ge hc).le (Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  have h := charge_windows hw (by positivity : 0 ≤ δ*H/2) claim a N
  change δ*H*misses (AllScales k H δ) a N ≤ 2*blockSum w a (N+H)
  linarith only [h]

theorem scale_count : ∃ C : ℝ, 0 < C ∧ ∀ k r H a N : ℕ, 0 < H → H ≤ 2^r →
    ∀ δ : ℝ, 0 ≤ δ → Real.sqrt k * δ * misses (AllScales k H δ) a N ≤
      C * Real.sqrt ((r:ℝ)+2) * (N + H + (2:ℝ)^k) := by
  obtain ⟨C,hc,hh⟩ := uniform_shift
  refine ⟨4*C,by positivity,fun k r H a N hpos hH δ hδ => ?_⟩
  have aux (i : ℕ) (hi : i ∈ range (2*H)) :=
    hh k (r+1) i a (N+H) (by
      rw [pow_succ']
      exact (mem_range.mp hi).le.trans (Nat.mul_le_mul_left _ hH))
  have hs := sum_le_sum aux
  rw [← mul_sum,sum_const,card_range,nsmul_eq_mul] at hs
  have he : blockSum (fun n => localLoss k n (2*H)) a (N+H) =
      ∑ i ∈ range (2*H), pairMiss k i a (N+H) := by
    simp only [localLoss,blockSum,pairMiss]
    rw [sum_comm]
  have hb := adaptive_loss k H a N hδ
  rw [he] at hb
  push_cast at hs
  rw [show (r:ℝ)+1+1 = r+2 by ring] at hs
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < H by positivity)
  linarith only [hs,mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg k)]

end

end FormalDerivativeCollatz.Coupling
