import FormalDerivativeCollatz.CoupledExitHeight

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1200000

/-- 从指定出口到紧接着的下一个出口，严格排除两端之间的出口。 -/
def NextSectionExit (y n : ℕ) : Prop :=
  SectionExit y ∧ 0 < n ∧ BeforeNextExit y n ∧ SectionExit (shortcut^[n] y)

/-- 至少两个奇步接一个偶步时，末步给出第一次返回，且出口严格升高。 -/
theorem SectionExit.odd_return {y k w : ℕ} (hy : SectionExit y) (hk : 2 ≤ k)
    (he : y+1 = 2^k*w) (hw : w%2 = 1) :
    NextSectionExit y (k+1) ∧ 2*shortcut^[k+1] y+1 = 3^k*w ∧ y < shortcut^[k+1] y := by
  have history (i : ℕ) (hi : i ≤ k) :
      shortcut^[i] y+1 = 3^i*(2^(k-i)*w) ∧ oddSteps i y = i := by
    apply shifted_odd_run
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi, he]
  obtain ⟨ht,ho⟩ := shifted_odd_run k he
  have hev : shortcut^[k] y % 2 = 0 := by
    have hpar : (3^k*w)%2 = 1 := by simp [Nat.mul_mod, Nat.pow_mod, hw]
    omega
  have hu := twice_shortcut (shortcut^[k] y)
  rw [hev,pow_zero,one_mul,add_zero,← iterate_succ_apply' shortcut k y, ← Nat.add_one k] at hu
  have hr : k ∈ fastTimes y k := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    intro i hi
    rw [ho,(history i hi.le).2]
    omega
  have hf := hy.record_enters hr (by omega)
  have hn : BeforeNextExit y (k+1) := by
    intro i hi hl hv
    have hd : 3 ∣ shortcut^[i] y+1 := by
      rw [(history i (by omega)).1]
      exact dvd_mul_of_dvd_left (dvd_pow_self 3 hi.ne') _
    have := hv.spec.2.1
    omega
  have growth (r : ℕ) (hr : 2 ≤ r) : 2*2^r < 3^r := by
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rw [pow_succ 2 k, pow_succ 3 k]
      omega
  have hm := Nat.mul_lt_mul_of_pos_right (growth k hk) (show 0 < w by omega)
  rw [mul_assoc] at hm
  exact ⟨⟨hy,by omega,hn,by rwa [SectionExit,hu]⟩,by omega,by omega⟩

/-- 对任意出口，第一次返回不论何种分支都受同一幂次上界限制。
在返回前最后一次中间除二后，余段只可能是全奇再除二。 -/
theorem NextSectionExit.last_run_all {y n : ℕ} (h : NextSectionExit y n) :
    ∃ i k w : ℕ, n = i+k+1 ∧ (i = 0 ∨ shortcut^[i] y < y) ∧
      shortcut^[i] y + 1 = 2^k*w ∧ 2*shortcut^[n] y + 1 = 3^k*w ∧ w%2 = 1 := by
  classical
  obtain ⟨hy,hp,hb,hn⟩ := h
  obtain ⟨p,rfl⟩ : ∃ p, n = p+1 := ⟨n-1,by omega⟩
  have he : shortcut^[p] y % 2 = 0 := by
    by_contra! hh
    have hs := twice_shortcut (shortcut^[p] y)
    rw [show shortcut^[p] y % 2 = 1 by omega,pow_one,← iterate_succ_apply' shortcut p y, ← Nat.add_one p] at hs
    have := hn.spec.2.1
    omega
  have hs := twice_shortcut (shortcut^[p] y)
  rw [he,pow_zero,one_mul,add_zero,← iterate_succ_apply' shortcut p y, ← Nat.add_one p] at hs
  have aux (j : ℕ) (hj : j ≤ p) :
      ∃ i k w : ℕ, j = i+k ∧ (i = 0 ∨ shortcut^[i] y < y) ∧
        shortcut^[i] y+1 = 2^k*w ∧ shortcut^[j] y+1 = 3^k*w := by
    induction j with
    | zero => exact ⟨0,0,y+1,rfl,Or.inl rfl,by simp,by simp⟩
    | succ j ih =>
      rcases Nat.mod_two_eq_zero_or_one (shortcut^[j] y) with hv|hv
      · exact ⟨j+1,0,shortcut^[j+1] y+1,rfl,
          Or.inr (hy.intermediate_drop_all hb (by omega) hv),by simp,by simp⟩
      obtain ⟨i,k,w,hj',hi,hw,ht⟩ := ih (by omega)
      have hpar : w%2 = 0 := by
        have hmod : (3^k*w)%2 = w%2 := by simp [Nat.mul_mod,Nat.pow_mod]
        omega
      obtain ⟨v,rfl⟩ := Nat.dvd_of_mod_eq_zero hpar
      have hu := twice_shortcut (shortcut^[j] y)
      rw [hv,pow_one,← iterate_succ_apply' shortcut j y, ← Nat.add_one j] at hu
      refine ⟨i,k+1,v,by omega,hi,by rw [hw,pow_succ,mul_assoc],?_⟩
      rw [show 3^k*(2*v) = 2*(3^k*v) by ring] at ht
      rw [pow_succ', mul_assoc]
      omega
  obtain ⟨i,k,w,hp',hi,hw,ht⟩ := aux p le_rfl
  have hpar : (3^k*w)%2 = w%2 := by simp [Nat.mul_mod,Nat.pow_mod]
  exact ⟨i,k,w,by omega,hi,hw,by omega,by omega⟩

/-- 以五次幂与八次幂比较，保留平移后的精确整数。 -/
theorem NextSectionExit.power_bound_all {y n : ℕ} (h : NextSectionExit y n) :
    (2*shortcut^[n] y+1)^5 ≤ (y+1)^8 := by
  obtain ⟨i,k,w,_,hi,hw,ht,hp⟩ := h.last_run_all
  have hl : shortcut^[i] y ≤ y := by rcases hi with rfl|hi; exact le_rfl; exact hi.le
  rw [ht]
  calc
    _ = (3^5)^k * w^5 := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm k 5]
    _ ≤ (2^8)^k * w^8 := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
      (Nat.pow_le_pow_right (by omega) (by decide))
    _ = (shortcut^[i] y+1)^8 := by rw [hw,mul_pow,← pow_mul,← pow_mul,mul_comm 8 k]
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

theorem NextSectionExit.last_run {y n : ℕ} (h : NextSectionExit y n) (hm : ¬HitsOne y) :
    ∃ i k w : ℕ, n = i+k+1 ∧ (i = 0 ∨ shortcut^[i] y < y) ∧
      shortcut^[i] y + 1 = 2^k*w ∧ 2*shortcut^[n] y + 1 = 3^k*w ∧ w%2 = 1 := by
  clear hm
  exact h.last_run_all

theorem NextSectionExit.power_bound {y n : ℕ} (h : NextSectionExit y n) (hm : ¬HitsOne y) :
    (2*shortcut^[n] y+1)^5 ≤ (y+1)^8 := by
  clear hm
  exact h.power_bound_all

end FormalDerivativeCollatz.Coupling
