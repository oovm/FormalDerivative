import FormalDerivativeCollatz.CoupledExitBudget

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1000000

/-- 对未归轨道，非空前缀的分数非正时，累积的真实加一仍不足以保住起点高度。 -/
theorem nonpositive_score_drop {y t : ℕ} (hy : 0 < y) (hn : ¬HitsOne y)
    (ht : 0 < t) (hs : 8*oddSteps t y ≤ 5*t) : shortcut^[t] y < y := by
  have hf (i : ℕ) : 64 ≤ shortcut^[i] y :=
    le_of_not_gt fun h => hn ((hits_shortcut y i).mpr (small_hits (shortcut_pos_iterate hy i) h))
  let b := oddSteps t y
  have h : 64^b * (2^t * shortcut^[t] y) ≤ 193^b * y :=
    shortcut_floor_bound 64 t y (fun i _ => hf i)
  by_contra! hge
  have he := (Nat.mul_le_mul_left (64^b) (Nat.mul_le_mul_left (2^t) hge)).trans h
  rw [← mul_assoc] at he
  have hh := Nat.le_of_mul_le_mul_right he hy
  by_cases hb : b = 0
  · rw [hb,pow_zero,pow_zero,one_mul] at hh
    exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) ht.ne').not_ge hh
  have hu : (193^b)^5 < (64^b * 2^t)^5 := by
    calc
      _ = (193^5)^b := by rw [← pow_mul,← pow_mul,mul_comm b]
      _ < (64^5*2^8)^b := Nat.pow_lt_pow_left (by decide) hb
      _ = (64^b)^5*2^(8*b) := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm 5 b]
      _ ≤ (64^b)^5*2^(5*t) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)
      _ = _ := by rw [mul_pow,← pow_mul 2 t,mul_comm t]
  exact hu.not_ge (Nat.pow_le_pow_left hh 5)

/-- 相邻两次退出之间，每个已经走完的中间偶步都落在出发点以下。 -/
theorem SectionExit.intermediate_drop {y t n : ℕ} (hy : SectionExit y)
    (hm : ¬HitsOne y) (hn : BeforeNextExit y n) (ht : t+1 < n)
    (he : shortcut^[t] y % 2 = 0) : shortcut^[t+1] y < y :=
  nonpositive_score_drop (lt_trans (by decide) hy.spec.1) hm (by omega)
    (hy.even_budget hn ht he)

/-- 在截面内持续走奇步，若二幂超过入口加一，则在给定期限内必已退出。 -/
theorem FlexibleSection.exit_by {z L : ℕ} (hz : FlexibleSection z) (hl : z+1 < 2^L) :
    ∃ i : ℕ, 0 < i ∧ i ≤ L ∧ SectionExit (shortcut^[i] z) := by
  obtain ⟨t,hv,he⟩ := hz.reaches_exit
  have hd := (hz.run_iff t).mp hv
  have ht := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_of_dvd (by omega : 0 < z+1) hd).trans_lt hl)
  exact ⟨t+1,by omega,by omega,he⟩

/-- 若出口 y 永不到一，首次严格超过一次偶步代价的时刻至多与其位数成正比。
此时已进入放宽截面，整数的高度严格小于 4y。 -/
theorem SectionExit.early_entry {y m : ℕ} (hy : SectionExit y) (hm : ¬HitsOne y)
    (hp : 0 < m) (hu : y ≤ 2^m) :
    ∃ t ≤ 2064*m, FlexibleSection (shortcut^[t] y) ∧ shortcut^[t] y < 4*y := by
  have hpos : 0 < y := lt_trans (by decide) hy.spec.1
  have hf (i : ℕ) : 64 ≤ shortcut^[i] y :=
    le_of_not_gt fun h => hm ((hits_shortcut y i).mpr (small_hits (shortcut_pos_iterate hpos i) h))
  have h0 := miss_crosses_record hpos hp hu hm
  have hc : 5*(2064*m)+5 < 8*oddSteps (2064*m) y := by omega
  have hex : ∃ t : ℕ, 5*t+5 < 8*oddSteps t y := ⟨_,hc⟩
  have ht := Nat.find_spec hex
  have hr : Nat.find hex ∈ fastTimes y (Nat.find hex) := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    intro i hi
    have := Nat.find_min hex hi
    omega
  refine ⟨_,Nat.find_min' hex hc,hy.record_enters hr ht,?_⟩
  have hb : 8*oddSteps (Nat.find hex) y ≤ 5*Nat.find hex+8 := by
    cases he : Nat.find hex with
    | zero => simp [oddSteps]
    | succ j =>
      have h := Nat.find_min hex (show j < Nat.find hex by omega)
      rw [oddSteps_succ]
      omega
  have hpow := record_height_bound (fun i _ => hf i) hb
  have hh : (shortcut^[Nat.find hex] y)^5 < (4*y)^5 := by
    rw [mul_pow]
    exact hpow.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))
  exact lt_of_not_ge fun h => hh.not_ge (Nat.pow_le_pow_left h _)

/-- 以任意容纳 y 的正位数 m 给出下一次退出期限。 -/
theorem SectionExit.next_by {y m : ℕ} (hy : SectionExit y) (hm : ¬HitsOne y)
    (hp : 0 < m) (hu : y ≤ 2^m) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 2065*m+3 ∧ BeforeNextExit y n ∧ SectionExit (shortcut^[n] y) := by
  classical
  obtain ⟨t,ht,hf,hz⟩ := hy.early_entry hm hp hu
  have hlt : shortcut^[t] y+1 < 2^(m+3) := by rw [pow_add]; omega
  obtain ⟨i,hi,hi',he⟩ := hf.exit_by hlt
  rw [← iterate_add_apply] at he
  have hex : ∃ n : ℕ, 0 < n ∧ SectionExit (shortcut^[n] y) := ⟨i+t,by omega,he⟩
  have hh := Nat.find_spec hex
  have hb := Nat.find_min' hex (show 0 < i+t ∧ SectionExit (shortcut^[i+t] y) from ⟨by omega,he⟩)
  exact ⟨_,hh.1,by omega,fun j hj hlt he => Nat.find_min hex hlt ⟨hj,he⟩,hh.2⟩

end FormalDerivativeCollatz.Coupling
