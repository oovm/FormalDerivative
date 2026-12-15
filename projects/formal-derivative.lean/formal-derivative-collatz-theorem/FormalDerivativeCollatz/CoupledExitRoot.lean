import FormalDerivativeCollatz.CoupledExitPairs

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1200000

/-- 没有全奇段接一次除二的相邻来源。允许其他来源存在。 -/
def ExitRoot (z : ℕ) : Prop :=
  SectionExit z ∧ ¬∃ x k, OddExitRun x k ∧ shortcut^[k+1] x = z

/-- 在所有永不到一的出口中取最小者，不要求它是所有未归整数中的最小者。 -/
structure LeastMissExit (m : ℕ) : Prop where
  start : SectionExit m
  miss : ¬HitsOne m
  least : ∀ x, SectionExit x → ¬HitsOne x → m ≤ x

theorem leastMissExit_of_failure (hf : ¬IntegerCollatz) : ∃ m, LeastMissExit m := by
  classical
  have hex : ∃ y, SectionExit y ∧ ¬HitsOne y := by
    by_contra! hall
    apply hf
    intro x hx
    change HitsOne x
    by_contra hn
    obtain ⟨t,_,ht⟩ := miss_late_exit hx hn 0
    exact hn ((hits_shortcut x t).mpr (hall _ ht))
  obtain ⟨hy,hn⟩ := Nat.find_spec hex
  exact ⟨_,hy,hn,fun x hx hm => Nat.find_min' hex ⟨hx,hm⟩⟩

theorem LeastMissExit.root {m : ℕ} (h : LeastMissExit m) : ExitRoot m := by
  refine ⟨h.start,?_⟩
  rintro ⟨x,k,hx,he⟩
  have hl := hx.adjacent.2
  rw [he] at hl
  apply hl.not_ge (h.least x hx.start ?_)
  intro hh
  apply h.miss
  rw [← he]
  exact (hits_shortcut x (k+1)).mp hh

/-- 只要共同终点在最小未归出口的同一条轨道上，所有不同于全奇来源的
相邻来源都至少为 3m+1，即使另一条来路不在该轨道上。 -/
theorem LeastMissExit.foreign_source {m x k y n t : ℕ} (h : LeastMissExit m)
    (hx : OddExitRun x k) (g : NextSectionExit y n) (ht : shortcut^[n] y = shortcut^[t] m)
    (he : shortcut^[n] y = shortcut^[k+1] x) (hd : y ≠ x) :
    3*m+1 ≤ y ∧ (3*m+1 = y → x = m ∧ n = k+1 ∧ shortcut y = shortcut m) := by
  have hl : m ≤ x := by
    apply h.least _ hx.start
    intro hh
    apply h.miss
    apply (hits_shortcut m t).mpr
    rw [← ht,he]
    exact (hits_shortcut x (k+1)).mp hh
  obtain ⟨hg,hg'⟩ := hx.gap g he hd
  refine ⟨by omega,?_⟩
  intro heq
  have hm : x = m := by omega
  subst x
  exact ⟨rfl,hg' heq⟩

/-- 在最小未归出口的三倍以内，每段相邻退出要么自身全奇后除二，
要么落到没有这种来源的出口。界限制出发点，不限制终点和时刻。 -/
theorem LeastMissExit.window {m y n t : ℕ} (h : LeastMissExit m)
    (g : NextSectionExit y n) (hy : y ≤ 3*m) (ht : shortcut^[n] y = shortcut^[t] m) :
    ExitRoot (shortcut^[n] y) ∨ ∃ k, OddExitRun y k ∧ n = k+1 := by
  by_cases ha : ∃ x k, OddExitRun x k ∧ shortcut^[k+1] x = shortcut^[n] y
  · obtain ⟨x,k,hx,he⟩ := ha
    have eq : y = x := by
      by_contra hd
      have := (h.foreign_source hx g ht he.symm hd).1
      omega
    subst x
    rcases hx.fork g he.symm with ⟨_,hn⟩|⟨i,r,hi,hr,_,hv⟩
    · exact Or.inr ⟨k,hx,hn⟩
    have hg := hx.grow hi.le
    rcases g.inner_one hr (by omega) with rfl|hl
    · simp only [iterate_zero_apply] at hv
      omega
    omega
  exact Or.inl ⟨g.2.2.2,ha⟩

/-- 若最小未归出口存在，同一轨道上从三倍范围内出发的任何非上升段，
其终点都没有全奇相邻来源。 -/
theorem LeastMissExit.nonrise_root {m j n : ℕ} (h : LeastMissExit m)
    (g : NextSectionExit (shortcut^[j] m) n) (hy : shortcut^[j] m ≤ 3*m)
    (hl : shortcut^[n] (shortcut^[j] m) ≤ shortcut^[j] m) :
    ExitRoot (shortcut^[n] (shortcut^[j] m)) := by
  rcases h.window g hy (iterate_add_apply shortcut n j m).symm with hr|⟨k,hk,rfl⟩
  · exact hr
  exact (hk.adjacent.2.not_ge hl).elim

end FormalDerivativeCollatz.Coupling
