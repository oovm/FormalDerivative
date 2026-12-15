import FormalDerivativeCollatz.CoupledCounting

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical Topology
noncomputable section

def Synced (k m n : ℕ) : Prop :=
  ∀ i ≤ m, shortcut^[k] n = shortcut^[k] (n+i) ∧ oddSteps k n = oddSteps k (n+i)

def misses (P : ℕ → Prop) (a N : ℕ) : ℝ :=
  ((range N).filter fun t => ¬ P (a+t)).card

theorem misses_sum (P : ℕ → Prop) (a N : ℕ) :
    misses P a N = ∑ t ∈ range N, if ¬ P (a+t) then (1:ℝ) else 0 := by
  rw [misses,sum_boole]

theorem misses_le (P : ℕ → Prop) (a N : ℕ) : misses P a N ≤ N := by
  unfold misses
  exact_mod_cast (card_filter_le _ _).trans (card_range N).le

theorem misses_add (P : ℕ → Prop) (a N M : ℕ) :
    misses P a (N+M) = misses P a N + misses P (a+N) M := by
  simp only [misses_sum,sum_range_add,add_assoc]

def risk (m k : ℕ) : ℝ := ∑ i ∈ range (m+1), survival k (0,(i:ℤ))

theorem risk_zero (m : ℕ) : Tendsto (risk m) atTop (𝓝 0) := by
  change Tendsto (fun k => ∑ i ∈ range (m+1), survival k (0,(i:ℤ))) atTop (𝓝 0)
  simpa only [sum_const_zero] using
    (tendsto_finsetSum (f := fun i k : ℕ => survival k (0,(i:ℤ)))
      (a := fun _ => (0:ℝ)) (range (m+1)) (fun i _ => survival_tendsto_zero _))

theorem block_bound (k m a : ℕ) :
    misses (Synced k m) a (2^k) ≤ (2:ℝ)^k * risk m k := by
  rw [misses_sum,risk,mul_sum]
  simp_rw [← pair_exact k a]
  rw [sum_comm (s := range (m+1))]
  refine sum_le_sum fun t _ => ?_
  have hn (i : ℕ) (_ : i ∈ range (m+1)) : 0 ≤ failure k (a+t) (a+t+i) 0 0 := by
    unfold failure
    split <;> norm_num
  split
  · next h =>
      unfold Synced at h
      push Not at h
      obtain ⟨i,hi,hb⟩ := h
      refine le_trans ?_ (single_le_sum hn (mem_range.mpr (Nat.lt_succ_of_le hi)))
      simp only [failure,zero_add]
      split
      · next he => exact (hb he.1 he.2).elim
      · exact le_rfl
  · exact sum_nonneg hn

theorem synced_density (m : ℕ) (a : ℕ → ℕ) :
    Tendsto (fun k => misses (Synced k m) (a k) (2^k) / (2:ℝ)^k) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (risk_zero m) ?_ ?_
  · intro k
    unfold misses
    positivity
  · intro k
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^k),mul_comm]
    exact block_bound k m (a k)

theorem translated_bound (k m a N : ℕ) :
    misses (Synced k m) a N ≤ (N:ℝ)*risk m k + (2:ℝ)^k := by
  have hblocks (q : ℕ) :
      misses (Synced k m) a (2^k*q) ≤ ((2:ℝ)^k*q)*risk m k := by
    induction q with
    | zero => simp [misses]
    | succ q ih =>
      rw [Nat.mul_succ,misses_add,Nat.cast_succ,mul_add,mul_one,add_mul]
      exact add_le_add ih (block_bound k m _)
  have hn : 0 ≤ risk m k := sum_nonneg fun i _ => (survival_bounds _ _).1
  have hq : (2:ℝ)^k * ↑(N / 2^k) ≤ (N:ℝ) := by exact_mod_cast Nat.mul_div_le N (2^k)
  have hr : ((N % 2^k : ℕ):ℝ) ≤ (2:ℝ)^k := by
    exact_mod_cast (Nat.mod_lt N (Nat.two_pow_pos k)).le
  conv_lhs => rw [← Nat.div_add_mod N (2^k),misses_add]
  exact add_le_add ((hblocks _).trans (mul_le_mul_of_nonneg_right hq hn))
    ((misses_le _ _ _).trans hr)

theorem uniform_sync (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k N₀ : ℕ, ∀ N ≥ N₀, ∀ a : ℕ, misses (Synced k m) a N < ε*N := by
  obtain ⟨k,hk⟩ := ((risk_zero m).eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨N₀,h₀⟩ := exists_nat_gt ((2:ℝ)^k/(ε/2))
  refine ⟨k,N₀,fun N hN a => ?_⟩
  have hle : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  have hL := (div_lt_iff₀ (half_pos hε)).mp (h₀.trans_le hle)
  refine (translated_bound k m a N).trans_lt ?_
  linarith only [hL,mul_le_mul_of_nonneg_left hk.le (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

end

end FormalDerivativeCollatz.Coupling
