import FormalDerivativeCollatz.CoupledPackingParity

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Use every other multiple of 2^(L+1) strictly after the starting point. -/
def trialEdge (X L i : ℕ) := 2^(L+2)*(X/2^(L+2)+1+i) + (2^(L+1)-1)

theorem trial_long (X L i : ℕ) : LongEdge L (trialEdge X L i) := by
  let s := X/2^(L+2)+1+i
  refine ⟨2*s+1,⟨s,rfl⟩,?_⟩
  change 2^(L+2)*s + (2^(L+1)-1) + 1 = 2^(L+1)*(2*s+1)
  rw [add_assoc,Nat.sub_add_cancel (Nat.two_pow_pos _),pow_succ 2 (L+1)]
  ring

theorem trial_injective (X L : ℕ) : Injective (trialEdge X L) := by
  intro i j he
  unfold trialEdge at he
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel he))

theorem trial_interval {i b : ℕ} (X L : ℕ) (hi : i < b) :
    X < trialEdge X L i ∧ trialEdge X L i+1 ≤ X+2^(L+2)*(b+1) := by
  have ha := Nat.lt_mul_div_succ X (Nat.two_pow_pos (L+2))
  have hb := Nat.mul_div_le X (2^(L+2))
  have hc := Nat.mul_le_mul_left (2^(L+2)) (show 1+i ≤ b by omega)
  have hd : 1 ≤ 2^(L+1) := Nat.two_pow_pos _
  have he : (2:ℕ)^(L+1) ≤ 2^(L+2) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold trialEdge
  rw [mul_add,mul_add,mul_one]
  rw [mul_add,mul_one] at ha hc
  rw [mul_add,mul_one]
  omega

theorem trial_packing {X L : ℕ} (hr : 64 ≤ gridOrder X)
    (hx : 2^(L+2)*gridOrder X ≤ X) : EdgePacking X L (trialEdge X L) := by
  classical
  let R := gridOrder X
  let d := R.sqrt
  have hd : 8 ≤ d := Nat.le_sqrt.mpr hr
  have hk : meshOrder X ≤ d := by
    unfold meshOrder
    exact Nat.findGreatest_le _
  have hb : d/8+1 ≤ d := by omega
  have hw : 2^(L+2)*(d/8+1)*d ≤ X := by
    rw [mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right d hb).trans (Nat.sqrt_le _))) hx
  refine ⟨?_,?_⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := trial_interval X L (show i < d/8 from hi)
    have h₃ := (Nat.le_mul_of_pos_right _ (show 0 < d by omega)).trans hw
    have h₄ := (Nat.mul_le_mul_left _ hk).trans hw
    refine ⟨h₁,by omega,?_,?_⟩
    · have h₅ := Nat.mul_le_mul_left (meshOrder X) h₂
      linarith only [h₄,h₅,Nat.zero_le X]
    · exact fun _ hl _ hm => long_opposite (trial_long X L i) (trial_long X L i) hl hm
  · intro i _ j _ hn he
    obtain ⟨x,y,l,m,h₁,h₂,hl,hm,_,_,_,hxy⟩ := he
    exact hn (trial_injective X L (long_readings (trial_long X L i) (trial_long X L j)
      h₁ h₂ hl hm hxy).1)

theorem no_packing_requires_time {X L : ℕ} (hr : 64 ≤ gridOrder X)
    (hc : ∀ u, ¬EdgePacking X L u) : X < 2^(L+2)*gridOrder X :=
  lt_of_not_ge (fun h => hc _ (trial_packing hr h))

end FormalDerivativeCollatz.Coupling
