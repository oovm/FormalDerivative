import FormalDerivativeCollatz.CoupledContactLocation

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

def contactTime (X : ℕ) :=
  Nat.log 2 X + Nat.log 2 (3^(Nat.log 2 X)) - 92*(gridOrder X).sqrt

theorem contact_log_loss {N A d : ℕ} (hn : N ≤ A+18*d) :
    Nat.log 2 (3^N) ≤ Nat.log 2 (3^A) + 36*d := by
  have ht : (3:ℕ)^N < 2^(Nat.log 2 (3^A) + 36*d + 1) := by
    rw [show Nat.log 2 (3^A) + 36*d + 1 = (Nat.log 2 (3^A)).succ+36*d by omega,pow_add]
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 3) hn
    rw [pow_add] at h₁
    have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) (3^A)
    have h₃ : 3^(18*d) ≤ (2:ℕ)^(36*d) := by
      rw [show 36*d = 2*(18*d) by omega,pow_mul (2:ℕ) 2 (18*d)]
      exact Nat.pow_le_pow_left (by decide : 3 ≤ (2:ℕ)^2) (18*d)
    exact h₁.trans_lt ((Nat.mul_lt_mul_of_pos_right h₂ (by positivity)).trans_le
      (Nat.mul_le_mul_left _ h₃))
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) ht)

theorem contact_time_bound {X A q : ℕ} (ha : Nat.log 2 X < A+18*(gridOrder X).sqrt)
    (hq : q < 2*(gridOrder X).sqrt) (hr : 1 ≤ gridOrder X) :
    15*q+2*(4*(gridOrder X).sqrt)+2 ≤ A ∧
    2^(contactTime X-A+(15*q+2*(4*(gridOrder X).sqrt))) ≤ 3^A := by
  have hR : gridOrder X * 5127 ≤ Nat.log 2 X := Nat.div_mul_le_self _ _
  have hd := Nat.sqrt_le_self (gridOrder X)
  have hh : A ≤ Nat.log 2 (3^A) :=
    Nat.le_log_of_pow_le (by decide) (Nat.pow_le_pow_left (by decide) _)
  have he := contact_log_loss ha.le
  unfold contactTime
  exact ⟨by omega,(Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
    Nat.log 2 X + Nat.log 2 (3^(Nat.log 2 X)) - 92*(gridOrder X).sqrt - A +
      (15*q+2*(4*(gridOrder X).sqrt)) ≤ Nat.log 2 (3^A))).trans
        (Nat.pow_log_le_self 2 (by positivity))⟩

theorem contact_family (X : ℕ) (hx : 0 < X) (hk : 12 ≤ meshOrder X) :
    let R := gridOrder X; let d := R.sqrt
    ∃ A q : ℕ, d ≤ q ∧ q < 2*d ∧ Nat.log 2 X < A+18*d ∧
      ∃ S : Finset ℕ, S.card = 2^(q-1) ∧
        (∀ u ∈ S, X < u ∧ u+1 ≤ 2*X ∧ meshOrder X*(u+1) ≤ (meshOrder X+12)*X ∧
          ByTick (u+1) (A+8*q+4*d) ∧
          ∀ l ≤ contactTime X, ∀ m, shortcut^[l] u ≠ shortcut^[m] (u+1)) ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ L, ¬HighContact R L u v) := by
  intro R d
  obtain ⟨hm,hkd⟩ := meshOrder_spec (by omega : 5 ≤ meshOrder X)
  have hdef : (gridOrder X).sqrt = d := rfl
  have hR : R*5127 ≤ Nat.log 2 X := Nat.div_mul_le_self _ _
  have hd : d ≤ R := Nat.sqrt_le_self R
  have ha : 12 ≤ d := hk.trans hkd
  have hb : d*d ≤ R := Nat.sqrt_le R
  have hc : 12*d ≤ R := (Nat.mul_le_mul_right d ha).trans hb
  obtain ⟨A,q,hq,hq',hA,hs⟩ := contact_mesh hx hm hk hkd (by omega)
  obtain ⟨S,hs',hu⟩ := branch_set A (4*d) (show 1 ≤ q by omega)
  obtain ⟨h₁,h₂⟩ := contact_time_bound hA hq' (by omega)
  refine ⟨A,q,hq,hq',hA,S,hs',?_,?_⟩
  · intro u h
    obtain ⟨hl,hr,hw⟩ := hs u (hu u h)
    exact ⟨hl,hr,hw,(hu u h).hit,(hu u h).delay h₁ h₂⟩
  · have aux (u : ℕ) (h : u ∈ S) (v : ℕ) (h' : v ∈ S) (hlt : u < v) (L : ℕ) :
        ¬HighContact R L u v :=
      (hu u h).no_contact (by exact hu v h') (by omega) (by omega) (by omega)
        (hx.trans (hs u (hu u h)).1) hlt
    intro u h v h' he L
    rcases he.lt_or_gt with ht|ht
    · exact aux u h v h' ht L
    · exact fun hh => aux v h' u h ht L (highContact_symm hh)

end FormalDerivativeCollatz.Coupling
