import FormalDerivativeCollatz.CoupledExitLedger

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1800000

/-- 从出口开始可直接拼接；对任意起点则只需先读完它的二进位。 -/
def HistoryStart (x d : ℕ) : Prop :=
  (SectionExit x ∧ d = 0) ∨ (7 ≤ d ∧ x < 2^d)

theorem late_fast_section {x t : ℕ} (hx : 0 < x) (hr : t ∈ fastTimes x t)
    (ht : 7 ≤ t) (hu : x < 2^t) : FlexibleSection (shortcut^[t] x) := by
  have hs := (mem_filter.mp hr).2 0 (by omega)
  rw [show oddSteps 0 x = 0 from rfl] at hs
  have hl : shortcut^[t] x < 3^oddSteps t x := by
    simpa using strict_block_endpoint (v := x) (k := t) (c := 1) (by simpa using hu)
  refine ⟨oddSteps t x,by omega,hl,?_⟩
  intro b hb hp
  obtain ⟨_,s,_,_,hw,ha⟩ := fastTimes_suffix hx hr hp hb
  exact ⟨s,hw,ha⟩

/-- 从任意正整数开始，位数之后的第一个严格超额已经足以重建整段历史。
在此之后每个未产生出口的偶步都不可能保留超额。 -/
theorem HistoryStart.even_before {x d t n : ℕ} (h : HistoryStart x d) (hx : 0 < x)
    (hb : BeforeNextExit x n) (ht : t+1 < n) (he : shortcut^[t] x % 2 = 0) :
    8*oddSteps (t+1) x ≤ 5*(t+1)+3*d := by
  classical
  rcases h with ⟨hy,rfl⟩|⟨hd,hu⟩
  · simpa using hy.even_budget hb ht he
  by_contra! hc
  rw [oddSteps_succ,he] at hc
  have hex : ∃ j, 5*j+3*d < 8*oddSteps j x := ⟨t,by omega⟩
  have hj := Nat.find_spec hex
  have hle := Nat.find_min' hex (show 5*t+3*d < 8*oddSteps t x by omega)
  have hr : Nat.find hex ∈ fastTimes x (Nat.find hex) := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    intro i hi
    have := Nat.find_min hex hi
    omega
  have hl := prefix_odds_le (Nat.find hex) x
  have hs := late_fast_section hx hr (by omega)
    (hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have ha := hb.persist hs hle (by omega : t < n)
  have hv := twice_shortcut (shortcut^[t] x)
  rw [he,pow_zero,one_mul,add_zero] at hv
  apply hb (t+1) (by omega) ht
  rwa [SectionExit,iterate_succ_apply',hv]

/-- 到第一次退出为止，分数超过初始位数预算的部分由最后全奇段负担。 -/
theorem HistoryStart.first_order {x d n : ℕ} (h : HistoryStart x d) (hx : 0 < x)
    (hb : BeforeNextExit x n) (hn : 0 < n) (hz : SectionExit (shortcut^[n] x)) :
    8*oddSteps n x + 5 ≤ 5*n + 3*d + 3*exitOrder (shortcut^[n] x) := by
  have aux (t : ℕ) (ht : t < n) :
      ∃ k, 3^k ∣ shortcut^[t] x+1 ∧ 8*oddSteps t x ≤ 5*t+3*d+3*k := by
    induction t with
    | zero => exact ⟨0,by simp,by simp [oddSteps]⟩
    | succ t ih =>
      rcases Nat.mod_two_eq_zero_or_one (shortcut^[t] x) with he|he
      · exact ⟨0,by simp,by simpa using h.even_before hx hb ht he⟩
      obtain ⟨k,hd,hk⟩ := ih (by omega)
      have hs := twice_shortcut (shortcut^[t] x)
      rw [he,pow_one,← iterate_succ_apply' shortcut t x,← Nat.add_one t] at hs
      have eq : 2*(shortcut^[t+1] x+1) = 3*(shortcut^[t] x+1) := by omega
      refine ⟨k+1,?_,?_⟩
      · apply ((by decide : Nat.Coprime 3 2).pow_left (k+1)).dvd_of_dvd_mul_left
        rw [eq,pow_succ']
        exact Nat.mul_dvd_mul_left 3 hd
      rw [oddSteps_succ,he]
      omega
  obtain ⟨t,rfl⟩ : ∃ t, n = t+1 := ⟨n-1,by omega⟩
  obtain ⟨k,hd,hk⟩ := aux t (by omega)
  have hs := twice_shortcut (shortcut^[t] x)
  rw [← iterate_succ_apply' shortcut t x,← Nat.add_one t] at hs
  have he : shortcut^[t] x % 2 = 0 := by
    by_contra! hh
    rw [show shortcut^[t] x % 2 = 1 by omega,pow_one] at hs
    have := hz.spec.2.1
    omega
  rw [he,pow_zero,one_mul,add_zero] at hs
  have hv : k ≤ exitOrder (shortcut^[t+1] x) := by
    apply ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by positivity :
      2*shortcut^[t+1] x+1 ≠ 0)).mp
    rwa [hs]
  rw [oddSteps_succ,he]
  omega

/-- 只有终点属于出口且三进阶至少二时才计入正贡献。 -/
noncomputable def exitWeight (z : ℕ) : ℕ := by
  classical
  exact if SectionExit z then 3*exitOrder z-5 else 0

/-- 只计时刻 1 到 n 的实际访问；起点不计。 -/
noncomputable def exitWeightSum (x n : ℕ) : ℕ :=
  ∑ i ∈ range n, exitWeight (shortcut^[i+1] x)

theorem exitWeightSum_split (x t n : ℕ) :
    exitWeightSum x (t+n) = exitWeightSum x t + exitWeightSum (shortcut^[t] x) n := by
  unfold exitWeightSum
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← iterate_add_apply,show i+1+t = t+i+1 by omega]

theorem HistoryStart.even_prefix {x d : ℕ} (h : HistoryStart x d) (hx : 0 < x)
    (t : ℕ) (he : shortcut^[t] x % 2 = 0) :
    8*oddSteps (t+1) x ≤ 5*(t+1)+3*d+exitWeightSum x (t+1) := by
  classical
  induction t using Nat.strong_induction_on generalizing x d with
  | ind t ih =>
    by_cases hb : BeforeNextExit x (t+1+1)
    · have := h.even_before hx hb (by omega : t+1 < t+1+1) he
      omega
    unfold BeforeNextExit at hb
    push Not at hb
    obtain ⟨i,hi,hl,hei⟩ := hb
    have hex : ∃ j, 0 < j ∧ SectionExit (shortcut^[j] x) := ⟨i,hi,hei⟩
    let j := Nat.find hex
    have hj : 0 < j ∧ SectionExit (shortcut^[j] x) := Nat.find_spec hex
    have hjl : j ≤ i := Nat.find_min' hex ⟨hi,hei⟩
    have first : BeforeNextExit x j := fun l hp hlt hv => Nat.find_min hex hlt ⟨hp,hv⟩
    have hf := h.first_order hx first hj.1 hj.2
    have hw : 3*exitOrder (shortcut^[j] x) ≤ exitWeightSum x j+5 := by
      have hm : j-1 ∈ range j := mem_range.mpr (by omega)
      have hs : exitWeight (shortcut^[j-1+1] x) ≤ exitWeightSum x j :=
        single_le_sum (f := fun r => exitWeight (shortcut^[r+1] x)) (fun _ _ => Nat.zero_le _) hm
      rw [Nat.sub_add_cancel hj.1,exitWeight,if_pos hj.2] at hs
      omega
    by_cases eq : j = t+1
    · rw [eq] at hf hw
      omega
    obtain ⟨r,hr⟩ : ∃ r, t = j+r := ⟨t-j,by omega⟩
    have hv : shortcut^[r] (shortcut^[j] x) % 2 = 0 := by
      rwa [← iterate_add_apply,add_comm r j,← hr]
    have ha := ih r (by omega) (show HistoryStart (shortcut^[j] x) 0 from Or.inl ⟨hj.2,rfl⟩)
      (shortcut_pos_iterate hx j) hv
    rw [show t+1 = j+(r+1) by omega,oddSteps_concat,exitWeightSum_split]
    omega

end FormalDerivativeCollatz.Coupling
