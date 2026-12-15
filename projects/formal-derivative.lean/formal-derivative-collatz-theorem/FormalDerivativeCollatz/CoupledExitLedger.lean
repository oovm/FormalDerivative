import FormalDerivativeCollatz.CoupledWeightedHigh

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1600000

/-- 读终点的三进阶，不需要知道来源，更不要求存在全奇相邻来源。 -/
def exitOrder (z : ℕ) : ℕ := (2*z+1).factorization 3

/-- 末次除二前的每个中间偶步都将分数压回非正。
因此正分数只能来自最后连续的奇步，且其长度给出三进整除。 -/
theorem NextSectionExit.suffix_credit {y n : ℕ} (g : NextSectionExit y n)
    {t : ℕ} (ht : t < n) :
    ∃ k, 3^k ∣ shortcut^[t] y + 1 ∧ 8*oddSteps t y ≤ 5*t+3*k := by
  induction t with
  | zero => exact ⟨0,by simp,by simp [oddSteps]⟩
  | succ t ih =>
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[t] y) with he|he
    · exact ⟨0,by simp,by simpa using g.1.even_budget g.2.2.1 ht he⟩
    obtain ⟨k,hd,hk⟩ := ih (by omega)
    have hs := twice_shortcut (shortcut^[t] y)
    rw [he,pow_one,← iterate_succ_apply' shortcut t y,← Nat.add_one t] at hs
    have eq : 2*(shortcut^[t+1] y+1) = 3*(shortcut^[t] y+1) := by omega
    refine ⟨k+1,?_,?_⟩
    · apply ((by decide : Nat.Coprime 3 2).pow_left (k+1)).dvd_of_dvd_mul_left
      rw [eq,pow_succ']
      exact Nat.mul_dvd_mul_left 3 hd
    rw [oddSteps_succ,he]
    omega

/-- 只读终点就能限制相邻退出之间的奇步超额。最后一次除二必付五分。 -/
theorem NextSectionExit.order_budget {y n : ℕ} (g : NextSectionExit y n) :
    8*oddSteps n y + 5 ≤ 5*n + 3*exitOrder (shortcut^[n] y) := by
  have hn := g.2.1
  obtain ⟨t,rfl⟩ : ∃ t, n = t+1 := ⟨n-1,by omega⟩
  obtain ⟨k,hd,hk⟩ := g.suffix_credit (show t < t+1 by omega)
  have hs := twice_shortcut (shortcut^[t] y)
  rw [← iterate_succ_apply' shortcut t y,← Nat.add_one t] at hs
  have he : shortcut^[t] y % 2 = 0 := by
    by_contra! hh
    rw [show shortcut^[t] y % 2 = 1 by omega,pow_one] at hs
    have := g.2.2.2.spec.2.1
    omega
  rw [he,pow_zero,one_mul,add_zero] at hs
  have hv : k ≤ exitOrder (shortcut^[t+1] y) := by
    apply ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by positivity :
      2*shortcut^[t+1] y+1 ≠ 0)).mp
    rwa [hs]
  rw [oddSteps_succ,he]
  omega

/-- 在整数分数上累计任意连续多段。C 是终点三进阶总和，N 为总时长，
h 为段数。每一段按真实时间接续，不允许跳过中间出口。 -/
inductive ExitLedger : ℕ → ℕ → ℕ → ℕ → Prop
  | nil {x : ℕ} (hx : SectionExit x) : ExitLedger x 0 0 0
  | cons {x t n h C : ℕ} (g : NextSectionExit x t)
      (tail : ExitLedger (shortcut^[t] x) n h C) :
      ExitLedger x (t+n) (h+1) (exitOrder (shortcut^[t] x)+C)

theorem ExitLedger.score {x n h C : ℕ} (p : ExitLedger x n h C) :
    8*oddSteps n x + 5*h ≤ 5*n+3*C := by
  induction p with
  | nil => simp [oddSteps]
  | cons g _ ih =>
    rw [oddSteps_concat]
    have := g.order_budget
    omega

theorem ExitLedger.endpoints {x n h C : ℕ} (p : ExitLedger x n h C) :
    SectionExit x ∧ SectionExit (shortcut^[n] x) ∧ h ≤ n := by
  induction p with
  | nil hx => exact ⟨hx,hx,le_rfl⟩
  | @cons x t n h C g _ ih =>
    rw [add_comm t n,iterate_add_apply]
    have := g.2.1
    exact ⟨g.1,ih.2.1,by omega⟩

/-- 对最小未归出口的任意非空前缀，时间与段数必须由同一批终点支付。
证明直接用完整轨道的实际高度，既不逐段假定上升，也不遗漏加一。 -/
theorem LeastMissExit.ledger {x n h C : ℕ} (hx : LeastMissExit x)
    (p : ExitLedger x n h C) (hh : 0 < h) :
    n+215*h < 129*C := by
  obtain ⟨_,hy,hn⟩ := p.endpoints
  have hp : 0 < x := by have := hx.start.spec.1; omega
  have ht : 0 < n := by omega
  have hl := hx.least _ hy ((hits_shortcut x n).mpr.mt hx.miss)
  have hs := p.score
  have hpos : 5*h < 3*C := by
    by_contra! h
    exact (nonpositive_score_drop hp hx.miss ht (by omega)).not_ge hl
  have hf (i : ℕ) (_ : i < n) : 64 ≤ shortcut^[i] x :=
    le_of_not_gt fun h => hx.miss ((hits_shortcut x i).mpr (small_hits (shortcut_pos_iterate hp i) h))
  have hw := weighted_height_bound (K := 3*C-5*h) hp ht hf (by omega)
  have ha := (Nat.mul_le_mul_left (2^n) (Nat.pow_le_pow_left hl 216)).trans_lt hw
  have hb := Nat.lt_of_mul_lt_mul_right ha
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hb
  omega

end FormalDerivativeCollatz.Coupling
