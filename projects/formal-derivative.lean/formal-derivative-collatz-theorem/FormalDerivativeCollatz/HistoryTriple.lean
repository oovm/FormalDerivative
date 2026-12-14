import FormalDerivativeCollatz.ReboundSection

/-! A cap at the third endpoint forces the last two candidate
predecessors. The third predecessor must exceed that cap. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem forced_under_cap {u v a B : ℕ}
    (ho : Odd u) (hv : Odd v) (he : 2^a*v = 3*u+1)
    (hu : u ≤ B) (hl : 3*B+1 < 8*v) : 2*v = 3*u+1 ∨ 4*v = 3*u+1 := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with h|h|h|h
  · rw [h,pow_zero,one_mul] at he
    have := Nat.odd_iff.mp ho
    have := Nat.odd_iff.mp hv
    omega
  · exact Or.inl (by simpa [h] using he)
  · exact Or.inr (by simpa [h] using he)
  · have hh := Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    norm_num at hh
    omega

theorem history_triple_obstruction {u v w z : ℕ} (hv : 4*v = 3*u+1)
    (hw : 4*w = 3*v+1) (hz : 2*z = 3*w+1) (hl : 486 ≤ z) : ¬ HistoryPeak z := by
  rintro (he|⟨p,hp,hu,hc⟩)
  · omega
  have ht : 3 ≤ 5*p := by
    by_contra! hn
    rw [show p = 0 by omega] at hu
    norm_num at hu
    omega
  obtain ⟨x,a,h,ho,hx,hb⟩ := (capped_arrival_iff hp le_rfl).mp hc
  let j := 5*p-3
  have hj : j+3 = 5*p := by unfold j; omega
  have h1 := h (j+2)
  rw [show j+2+1 = 5*p by omega,hx] at h1
  have ha := forced_under_cap (ho (j+2)) (by rw [← hx]; exact ho _) h1
    (B := z) (Nat.le_of_lt_succ (hb _ (by omega))) (by omega)
  have he1 : x (j+2) = w := by omega
  have h2 : 2^a (j+1)*x (j+2) = 3*x (j+1)+1 := h (j+1)
  have hd := forced_under_cap (ho (j+1)) (ho (j+2)) h2
    (B := z) (Nat.le_of_lt_succ (hb _ (by omega))) (by omega)
  have he2 : x (j+1) = v := by omega
  have hf := forced_under_cap (ho j) (ho (j+1)) (h j)
    (B := z) (Nat.le_of_lt_succ (hb _ (by omega))) (by omega)
  have := hb j (by omega)
  omega

end FormalDerivativeCollatz
