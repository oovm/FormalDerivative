import FormalDerivativeCollatz.CoupledTargetCriterion
import FormalDerivativeCollatz.CoupledSharp

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The even endpoint has exactly L+1 factors of two. -/
def LongEdge (L u : ℕ) : Prop := ∃ a, Odd a ∧ u+1 = 2^(L+1)*a

theorem long_ticks {L u a t : ℕ} (h : u+1 = 2^(L+1)*a) (ht : t ≤ L) :
    shortcut^[t] u + 1 = 2^(L-t+1)*(3^t*a) ∧
    shortcut^[t] (u+1) = 2^(L-t+1)*a := by
  have he : u+1 = 2^t*(2^(L-t+1)*a) := by
    rw [← mul_assoc,← pow_add,show t+(L-t+1) = L+1 by omega,h]
  exact ⟨(shifted_odd_run t he).1.trans (by ring),by rw [he,shortcut_even_run]⟩

theorem long_opposite {L u v l m : ℕ} (hu : LongEdge L u) (hv : LongEdge L v)
    (hl : l ≤ L) (hm : m ≤ L) : shortcut^[l] u ≠ shortcut^[m] (v+1) := by
  obtain ⟨a,_,ha⟩ := hu
  obtain ⟨b,_,hb⟩ := hv
  have h := (long_ticks ha hl).1
  have h' := (long_ticks hb hm).2
  rw [pow_succ',mul_assoc] at h h'
  omega

theorem long_equal_time {L a b l m : ℕ} (ha : Odd a) (hb : Odd b)
    (hl : l ≤ L) (hm : m ≤ L) (he : 2^(L-l+1)*a = 2^(L-m+1)*b) : l = m ∧ a = b := by
  have h := odd_successor_unique ha hb he
  subst b
  have hp : 0 < a := by have := Nat.odd_iff.mp ha; omega
  have ht := Nat.eq_of_mul_eq_mul_right hp he
  have he' := (Nat.pow_right_injective (by decide : 2 ≤ 2)) ht
  exact ⟨by omega,rfl⟩

theorem long_readings {L u v x y l m : ℕ} (hu : LongEdge L u) (hv : LongEdge L v)
    (hx : x = u ∨ x = u+1) (hy : y = v ∨ y = v+1)
    (hl : l ≤ L) (hm : m ≤ L) (he : shortcut^[l] x = shortcut^[m] y) :
    u = v ∧ x = y ∧ l = m := by
  have ho := long_opposite hu hv hl hm
  have ho' := long_opposite hv hu hm hl
  obtain ⟨a,ha,h₁⟩ := hu
  obtain ⟨b,hb,h₂⟩ := hv
  obtain ⟨ha₁,ha₂⟩ := long_ticks h₁ hl
  obtain ⟨hb₁,hb₂⟩ := long_ticks h₂ hm
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rw [he] at ha₁
    obtain ⟨rfl,h⟩ := long_equal_time (((by decide : Odd 3).pow).mul ha)
      (((by decide : Odd 3).pow).mul hb) hl hm (ha₁.symm.trans hb₁)
    have he' := Nat.eq_of_mul_eq_mul_left (by positivity) h
    subst b
    exact ⟨by omega,by omega,rfl⟩
  · exact (ho he).elim
  · exact (ho' he.symm).elim
  · rw [he] at ha₂
    obtain ⟨rfl,rfl⟩ := long_equal_time ha hb hl hm (ha₂.symm.trans hb₂)
    exact ⟨by omega,by omega,rfl⟩

end FormalDerivativeCollatz.Coupling
