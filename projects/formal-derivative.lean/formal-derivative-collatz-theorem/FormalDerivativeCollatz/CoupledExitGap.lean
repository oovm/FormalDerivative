import FormalDerivativeCollatz.CoupledExitFork
import FormalDerivativeCollatz.CoupledRunClass

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1200000

/-- 全奇段的两端分别给出精确二进阶和精确三进阶。 -/
theorem OddExitRun.factor {x k : ℕ} (h : OddExitRun x k) :
    ∃ w : ℕ, x+1 = 2^k*w ∧ 2*shortcut^[k+1] x+1 = 3^k*w ∧ w%2 = 1 ∧ w%3 ≠ 0 := by
  obtain ⟨w,hw⟩ := prefix_odd_divisor h.odd
  have hs := (shifted_odd_run k hw).1
  have hp : (3^k*w)%2 = w%2 := by simp [Nat.mul_mod,Nat.pow_mod]
  have he := h.even
  have ho : w%2 = 1 := by omega
  have hm := h.start.spec.2.1
  refine ⟨w,hw,(h.start.odd_return h.length hw ho).2.1,ho,?_⟩
  intro hd
  have hd' : 3 ∣ x+1 := hw ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hd) _
  omega

theorem OddExitRun.adjacent {x k : ℕ} (h : OddExitRun x k) :
    NextSectionExit x (k+1) ∧ x < shortcut^[k+1] x := by
  obtain ⟨w,hw,_,ho,_⟩ := h.factor
  obtain ⟨hn,_,hg⟩ := h.start.odd_return h.length hw ho
  exact ⟨hn,hg⟩

/-- 模三余一的中间点只能由偶步到达。 -/
theorem NextSectionExit.inner_one {y n t : ℕ} (g : NextSectionExit y n)
    (ht : t < n) (hm : shortcut^[t] y % 3 = 1) : t = 0 ∨ shortcut^[t] y < y := by
  cases t with
  | zero => exact Or.inl rfl
  | succ t =>
    refine Or.inr (g.1.intermediate_drop_all g.2.2.1 ht ?_)
    by_contra! h
    have hs := twice_shortcut (shortcut^[t] y)
    rw [show shortcut^[t] y % 2 = 1 by omega,pow_one,← iterate_succ_apply' shortcut t y,
      ← Nat.add_one t] at hs
    omega

/-- 竞争路径的分歧点不能超过其出发出口，且只在时刻零取等。 -/
theorem OddExitRun.competitor {x k y n : ℕ} (h : OddExitRun x k)
    (g : NextSectionExit y n) (he : shortcut^[n] y = shortcut^[k+1] x) (hd : y ≠ x) :
    ∃ i t : ℕ, i < k ∧ t < n ∧ n+i = t+k+1 ∧ shortcut^[t] y = 3*shortcut^[i] x+1 ∧
      3*shortcut^[i] x+1 ≤ y ∧ (3*shortcut^[i] x+1 = y → t = 0) := by
  rcases h.fork g he with ⟨hh,_⟩|⟨i,t,hi,ht,hc,hv⟩
  · exact (hd hh).elim
  refine ⟨i,t,hi,ht,hc,hv,?_⟩
  rcases g.inner_one ht (by omega) with rfl|hl
  · simp only [iterate_zero_apply] at hv
    omega
  omega

/-- 全奇来源是唯一最小的相邻来源。第二个来源至少为它的三倍加一；
取等时两段同长，且第一步就已汇合。 -/
theorem OddExitRun.gap {x k y n : ℕ} (h : OddExitRun x k)
    (g : NextSectionExit y n) (he : shortcut^[n] y = shortcut^[k+1] x) (hd : y ≠ x) :
    3*x+1 ≤ y ∧ (3*x+1 = y → n = k+1 ∧ shortcut y = shortcut x) := by
  obtain ⟨i,t,hi,_,hc,hv,hl,hz⟩ := h.competitor g he hd
  have hg := h.grow hi.le
  refine ⟨by omega,?_⟩
  intro ha
  have ht := hz (by omega)
  have hi0 : i = 0 := by omega
  have ho : x%2 = 1 := h.odd 0 (by have := h.length; omega)
  have hs := twice_shortcut x
  rw [ho,pow_one] at hs
  have hy := twice_shortcut y
  rw [show y%2 = 0 by omega,pow_zero,one_mul,add_zero] at hy
  exact ⟨by omega,by omega⟩

/-- 两条全奇来源在同一个出口结束，则起点与长度都相同。 -/
theorem OddExitRun.unique {x k y l : ℕ} (h : OddExitRun x k) (g : OddExitRun y l)
    (he : shortcut^[l+1] y = shortcut^[k+1] x) : y = x ∧ l = k := by
  have heq : y = x := by
    by_contra hd
    have := (h.gap g.adjacent.1 he hd).1
    have := (g.gap h.adjacent.1 he.symm (Ne.symm hd)).1
    omega
  subst y
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy l k with hl|hl|hl
  · have := h.odd l hl
    have := g.even
    omega
  · exact hl
  have := g.odd k hl
  have := h.even
  omega

end FormalDerivativeCollatz.Coupling
