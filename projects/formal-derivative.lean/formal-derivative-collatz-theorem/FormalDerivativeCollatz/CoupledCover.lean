import FormalDerivativeCollatz.CoupledPairs

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

/-- Possible pair indices, read backward from an odd tripling discrepancy. -/
def pairParents (x : ℕ) : List ℕ :=
  [x/2, x/6, 4*x, x-1, x/3-1, 3*x/4, 12*x+1, 3*x-2, x-2, 3*x/2, 3*x, x/4]

theorem pair_scale {x k : ℕ} (hx : x%2 = 1) (hk : k ∈ pairParents x) :
    k+1 ≤ 14*x ∧ x ≤ 6*(k+1) := by
  simp [pairParents] at hk
  omega

theorem pair_to_triple (hp : OrbitInvariant P) {k : ℕ} (hk : pairJump P k ≠ 0) :
    ∃ x, x%2 = 1 ∧ k ∈ pairParents x ∧ tripleDiff P x ≠ 0 := by
  by_contra! h
  apply hk
  have hc : k%4 = 3 ∨ k%4 = 2 ∨ k%8 = 0 ∨ k%8 = 1 ∨ k%8 = 4 ∨
      k%24 = 5 ∨ k%24 = 13 ∨ k%24 = 21 := by omega
  rcases hc with h₀|h₀|h₀|h₀|h₀|h₀|h₀|h₀
  · obtain ⟨t,rfl⟩ : ∃ t, k = 4*t+3 := ⟨k/4,by omega⟩
    have z0 := h (2*(4*t+3)+1) (by omega) (by simp [pairParents] <;> omega)
    rw [pair_four_three hp (k := 4*t+3) (by omega),z0]
    norm_num
  · obtain ⟨t,rfl⟩ : ∃ t, k = 4*t+2 := ⟨k/4,by omega⟩
    have z0 := h (8*t+5) (by omega) (by simp [pairParents] <;> omega)
    have z1 := h (24*t+15) (by omega) (by simp [pairParents] <;> omega)
    rw [pair_four_two hp t,z0,z1]
    norm_num
  · obtain ⟨t,rfl⟩ : ∃ t, k = 8*t := ⟨k/8,by omega⟩
    have z0 := h (16*t+1) (by omega) (by simp [pairParents] <;> omega)
    rw [pair_eight_zero hp t,z0]
    norm_num
  · obtain ⟨t,rfl⟩ : ∃ t, k = 8*t+1 := ⟨k/8,by omega⟩
    exact pair_eight_one hp t
  · obtain ⟨t,rfl⟩ : ∃ t, k = 8*t+4 := ⟨k/8,by omega⟩
    have z0 := h (2*t+1) (by omega) (by simp [pairParents] <;> omega)
    have z1 := h (8*t+5) (by omega) (by simp [pairParents] <;> omega)
    have z2 := h (24*t+15) (by omega) (by simp [pairParents] <;> omega)
    rw [pair_eight_four hp t,pair_four_two hp t,z0,z1,z2]
    norm_num
  · obtain ⟨t,rfl⟩ : ∃ t, k = 24*t+5 := ⟨k/24,by omega⟩
    have z0 := h (4*(8*t+1)+3) (by omega) (by simp [pairParents] <;> omega)
    rw [show 24*t+5 = 3*(8*t+1)+2 by omega,pair_three_two hp (8*t+1),z0]
    norm_num
  · obtain ⟨t,rfl⟩ : ∃ t, k = 24*t+13 := ⟨k/24,by omega⟩
    have z0 := h (2*t+1) (by omega) (by simp [pairParents] <;> omega)
    have z1 := h (8*t+5) (by omega) (by simp [pairParents] <;> omega)
    have z2 := h (24*t+15) (by omega) (by simp [pairParents] <;> omega)
    have z3 := h (2*(8*t+4)+1) (by omega) (by simp [pairParents] <;> omega)
    rw [show 24*t+13 = 3*(8*t+4)+1 by omega,pair_three_one hp (m := 8*t+4) (by omega),
      pair_eight_four hp t,pair_four_two hp t,z0,z1,z2,z3]
    norm_num
  · obtain ⟨t,rfl⟩ : ∃ t, k = 24*t+21 := ⟨k/24,by omega⟩
    have z0 := h (8*t+7) (by omega) (by simp [pairParents] <;> omega)
    have z1 := h (8*(4*t+3)+5) (by omega) (by simp [pairParents] <;> omega)
    have z2 := h (24*(4*t+3)+15) (by omega) (by simp [pairParents] <;> omega)
    rw [show 24*t+21 = 3*(8*t+7) by omega,pair_three_zero hp (m := 8*t+7) (by omega),
      show 2*(8*t+7) = 4*(4*t+3)+2 by omega,pair_four_two hp (4*t+3),z0,z1,z2]
    norm_num

end FormalDerivativeCollatz.Coupling
