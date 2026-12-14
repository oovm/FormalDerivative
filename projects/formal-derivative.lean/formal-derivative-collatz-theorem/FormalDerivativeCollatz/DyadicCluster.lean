import FormalDerivativeCollatz.CommonMinimum

/-! Place a whole common-minimum cluster inside any prescribed dyadic interval
once the scale dominates the chosen tree depth. -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

private theorem cluster_scale {A B u N : ℕ} (ha : 0 < A)
    (hN : A*(u+7) ≤ B*N) :
    ∃ H : ℕ, u < H ∧ B*N ≤ A*(H-1) ∧ 3*(A*H) ≤ 4*(B*N) := by
  let q := B*N/A
  have hq : u+7 ≤ q := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hN)
  have h₁ : A*q ≤ B*N := Nat.mul_div_le _ _
  have h₂ : B*N < A*(q+1) := by
    have := Nat.mod_lt (B*N) ha
    have he : B*N%A + A*q = B*N := Nat.mod_add_div _ _
    rw [mul_add,mul_one]
    omega
  have h₃ : A*7 ≤ B*N := (Nat.mul_le_mul_left A (show 7 ≤ u+7 by omega)).trans hN
  refine ⟨q+2,by omega,?_,?_⟩
  · exact h₂.le
  · rw [mul_add]
    omega

theorem CommonMinimum.close {y r n m : ℕ} (hn : CommonMinimum y r n)
    (hm : CommonMinimum y r m) (hy : 0 < y) :
    3^r * n < 3^r * m + 2^(7*r) := by
  have hl := hm.left
  have hu := hn.right
  have hp := Nat.mul_le_mul_left (2^(7*r)) hy
  have hm' : 0 < m := hy.trans_le (hm.lower 0)
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one] at hl
  have hpos : 0 < 3^r := by positivity
  have hmp := Nat.mul_le_mul_left (3^r) hm'
  omega

theorem escape_dyadic_cluster {x a : ℕ → ℕ}
    (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (hi : Injective x) {r N : ℕ} (hN : 2^(7*r)*(x 0+7) ≤ 3^r*N) :
    ∃ i, 3^r*N ≤ 2^(7*r) * (x i-1) ∧ ∃ t : Finset ℕ, t.card = 2^r ∧
      (∀ n ∈ t, N ≤ n ∧ n < 2*N ∧ CommonMinimum (x i) r n) ∧
      ∀ n ∈ t, ∀ m ∈ t, 3^r*n < 3^r*m + 2^(7*r) := by
  let A := 2^(7*r)
  let B := 3^r
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨H,hH,hl,hu⟩ := cluster_scale ha hN
  obtain ⟨i,hyi,hyj,hc⟩ := escape_minimum_cluster h ho hi hH
  obtain ⟨t,ht,hmin⟩ := hc r
  have hlo : B*N ≤ A*(x i-1) := hl.trans (Nat.mul_le_mul_left A (by omega))
  have hhi : A*x i < 2*(B*N) := by
    have hv := Nat.mul_lt_mul_of_pos_left hyj ha
    rw [mul_left_comm A 2,mul_left_comm A 3] at hv
    change 3*(A*H) ≤ 4*(B*N) at hu
    omega
  refine ⟨i,hlo,t,ht,?_,?_⟩
  · intro n hn
    have hp := hmin n hn
    refine ⟨Nat.le_of_mul_le_mul_left ?_ hb,show n < 2*N from ?_,hp⟩
    · exact (hlo.trans hp.left).trans (Nat.mul_le_mul_left _ (by omega))
    · have hv : B*n < B*(2*N) := (hp.right.trans_lt hhi).trans_eq (by rw [mul_left_comm])
      exact Nat.lt_of_mul_lt_mul_left hv
  · exact fun n hn m hm => (hmin n hn).close (hmin m hm) (by omega)

end FormalDerivativeCollatz
