import FormalDerivativeCollatz.CoupledTernaryCount
import FormalDerivativeCollatz.FloorDescent

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false
set_option maxHeartbeats 1000000

/- 所有小于 64 的正输入都归一。这里只检验统一时刻是否已在平凡周期上。 -/
set_option maxRecDepth 16000 in
theorem small_hits {n : ℕ} (hp : 0 < n) (hn : n < 64) : HitsOne n := by
  have h : ∀ j : Fin 64, shortcut^[100] j.val ≤ 2 := by decide +kernel
  have hu : shortcut^[100] n ≤ 2 := h ⟨n, hn⟩
  have hl := shortcut_pos_iterate hp 100
  apply (hits_shortcut n 100).mpr
  have aux (v : ℕ) (hv : 0 < v) (hw : v ≤ 2) : HitsOne v := by
    interval_cases v
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  exact aux _ hl hu

/-- 假想最小未归起点的真实加一损失由逐步下界控制。
若 43N 步只用至多 27N 个奇步，则终点已经低于起点。 -/
theorem LeastMiss.odd_drift {x : ℕ} (hx : LeastMiss x) {N : ℕ} (hn : 0 < N) :
    27*N < oddSteps (43*N) x := by
  have hf : 64 ≤ x := le_of_not_gt fun h => hx.miss (small_hits hx.pos h)
  have hb := shortcut_floor_bound 64 (43*N) x (fun j _ => hf.trans (hx.floor j))
  change 64^oddSteps (43*N) x * (2^(43*N) * shortcut^[43*N] x) ≤
    193^oddSteps (43*N) x * x at hb
  by_contra! ho
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le ho
  apply lt_irrefl (64^(27*N) * (2^(43*N) * x))
  calc
    _ = 64^a * (64^oddSteps (43*N) x * (2^(43*N) * x)) := by rw [ha, pow_add]; ring
    _ ≤ 193^a * (193^oddSteps (43*N) x * x) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) a)
        ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hx.floor (43*N)))).trans hb)
    _ = (193^27)^N * x := by rw [← pow_mul, ha, pow_add]; ring
    _ < (64^27 * 2^43)^N * x :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by decide) hn.ne') hx.pos
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring

/-- 比较各前缀的 8 倍奇步数减 5 倍总步数。严格新高要求所有非空后缀都超额。 -/
def fastTimes (x n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun t => ∀ i < t, 8*oddSteps i x + 5*t < 8*oddSteps t x + 5*i

theorem fastTimes_budget (x n : ℕ) :
    8*oddSteps n x ≤ 5*n + 3*(fastTimes x n).card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : ∀ i < n, 8*oddSteps i x + 5*n < 8*oddSteps n x + 5*i
    · cases n with
      | zero => simp [oddSteps]
      | succ n =>
        have hh : fastTimes x n ⊂ fastTimes x (n+1) := by
          refine ⟨filter_subset_filter _ (range_mono (by omega)), fun h => ?_⟩
          have he := h (show n+1 ∈ fastTimes x (n+1) from
            mem_filter.mpr ⟨mem_range.mpr (by omega), hn⟩)
          exact (Nat.lt_irrefl _) (mem_range.mp (mem_filter.mp he).1)
        have hc := card_lt_card hh
        have hp := ih n (by omega)
        rw [oddSteps_succ]
        omega
    · push Not at hn
      obtain ⟨i, hi, he⟩ := hn
      have hc : fastTimes x i ⊆ fastTimes x n := filter_subset_filter _ (range_mono (by omega))
      have := card_le_card hc
      have := ih i hi
      omega

theorem LeastMiss.frequent_fastTimes {x : ℕ} (hx : LeastMiss x) {N : ℕ} (hn : 0 < N) :
    N < 3*(fastTimes x (43*N)).card := by
  have := hx.odd_drift hn
  have := fastTimes_budget x (43*N)
  omega

end FormalDerivativeCollatz.Coupling
