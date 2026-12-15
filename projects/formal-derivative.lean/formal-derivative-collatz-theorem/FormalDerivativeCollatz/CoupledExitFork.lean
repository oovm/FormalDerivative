import FormalDerivativeCollatz.CoupledExitChain

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1200000

/-- 从出口 x 连走 k 个奇步，再除二。这里记录实际奇偶分支；
只知道间隔等于 k+1 并不保证这一条件。 -/
structure OddExitRun (x k : ℕ) : Prop where
  start : SectionExit x
  length : 2 ≤ k
  odd : ∀ i < k, shortcut^[i] x % 2 = 1
  even : shortcut^[k] x % 2 = 0

theorem oddExitRun_of_factor {x k w : ℕ} (hx : SectionExit x) (hk : 2 ≤ k)
    (he : x+1 = 2^k*w) (hw : w%2 = 1) : OddExitRun x k := by
  refine ⟨hx,hk,?_,?_⟩
  · intro i hi
    have ha : x+1 = 2^i*(2^(k-i)*w) := by
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hi.le,he]
    have ht := (shifted_odd_run i ha).1
    have hd : 2 ∣ shortcut^[i] x+1 := by
      rw [ht]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : k-i ≠ 0)) _) _
    omega
  have ht := (shifted_odd_run k he).1
  have hp : (3^k*w)%2 = 1 := by simp [Nat.mul_mod,Nat.pow_mod,hw]
  omega

theorem OddExitRun.step {x k : ℕ} (h : OddExitRun x k) {i : ℕ} (hi : i < k) :
    2*shortcut^[i+1] x = 3*shortcut^[i] x+1 := by
  have he := twice_shortcut (shortcut^[i] x)
  rwa [h.odd i hi,pow_one,← iterate_succ_apply' shortcut i x,← Nat.add_one i] at he

theorem OddExitRun.grow {x k : ℕ} (h : OddExitRun x k) {i : ℕ} (hi : i ≤ k) :
    x+i ≤ shortcut^[i] x := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := h.step (show i < k by omega)
    have := ih (by omega)
    omega

/-- 两个相邻出口段以相同的出口结束。沿全奇段反推，另一条路
要么完全相同，要么在某个奇步的另一前驱 3u+1 处并入。
时差随分歧位置一起保留，无须两段等长或未归。 -/
theorem OddExitRun.fork {x k y n : ℕ} (h : OddExitRun x k) (g : NextSectionExit y n)
    (he : shortcut^[n] y = shortcut^[k+1] x) :
    (y = x ∧ n = k+1) ∨ ∃ i t : ℕ, i < k ∧ t < n ∧ n+i = t+k+1 ∧
      shortcut^[t] y = 3*shortcut^[i] x+1 := by
  obtain ⟨hy,hn,hb,hz⟩ := g
  have aux (j t : ℕ) (hj : j ≤ k) (ht : t < n) (hc : n+j = t+k+1)
      (hm : shortcut^[t] y = shortcut^[j] x) :
      (y = x ∧ n = k+1) ∨ ∃ i r : ℕ, i < k ∧ r < n ∧ n+i = r+k+1 ∧
        shortcut^[r] y = 3*shortcut^[i] x+1 := by
    induction j generalizing t with
    | zero =>
      simp only [iterate_zero_apply] at hm
      have ht0 : t = 0 := by
        by_contra! hp
        exact hb t (by omega) ht (hm.symm ▸ h.start)
      subst t
      exact Or.inl ⟨hm,by omega⟩
    | succ j ih =>
      have hs := h.step (show j < k by omega)
      cases t with
      | zero =>
        simp only [iterate_zero_apply] at hm
        have := hy.spec.2.1
        omega
      | succ t =>
        have ha := twice_shortcut (shortcut^[t] y)
        rw [← iterate_succ_apply' shortcut t y,← Nat.add_one t,hm] at ha
        rcases Nat.mod_two_eq_zero_or_one (shortcut^[t] y) with hp|hp
        · rw [hp,pow_zero,one_mul,add_zero] at ha
          exact Or.inr ⟨j,t,by omega,by omega,by omega,ha.symm.trans hs⟩
        rw [hp,pow_one] at ha
        exact ih t (by omega) (by omega) (by omega) (by omega)
  obtain ⟨p,rfl⟩ : ∃ p, n = p+1 := ⟨n-1,by omega⟩
  have hs := twice_shortcut (shortcut^[k] x)
  rw [h.even,pow_zero,one_mul,add_zero,← iterate_succ_apply' shortcut k x,← Nat.add_one k] at hs
  have ht := twice_shortcut (shortcut^[p] y)
  rw [← iterate_succ_apply' shortcut p y,← Nat.add_one p] at ht
  have hp : shortcut^[p] y % 2 = 0 := by
    by_contra! hv
    rw [show shortcut^[p] y % 2 = 1 by omega,pow_one] at ht
    have := hz.spec.2.1
    omega
  rw [hp,pow_zero,one_mul,add_zero] at ht
  exact aux k p le_rfl (by omega) (by omega) (by omega)

end FormalDerivativeCollatz.Coupling
