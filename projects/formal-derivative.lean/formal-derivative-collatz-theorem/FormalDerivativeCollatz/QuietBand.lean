import FormalDerivativeCollatz.OddBoundary

/-! No selected jumps on one annulus forces the odd-index profile to be
constant on its inner dyadic band. A boundary would be divisible by every power of two. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 1200000

def QuietBand (P : ℕ → Prop) (M : ℕ) : Prop :=
  ∀ k, M-1 ≤ k → k < 24*M → pairJump P k = 0

variable {P : ℕ → Prop} {M : ℕ}

theorem QuietBand.copies (h : QuietBand P M) (hP : OrbitInvariant P) {k : ℕ}
    (hl : M-1 ≤ k) (hu : k < 12*M) :
    oddBit P (2*k) = oddBit P k ∧ oddBit P (2*k+1) = oddBit P k := by
  have he := hP.left_jump k
  have ho := hP.right_jump k
  rw [h _ hl (by omega)] at he
  rw [h _ (by omega) (by omega),neg_zero] at ho
  exact ⟨sub_eq_zero.mp he,sub_eq_zero.mp ho⟩

theorem QuietBand.triples (h : QuietBand P M) (hP : OrbitInvariant P) {k : ℕ}
    (hl : M-1 ≤ k) (hu : k < 2*M) :
    oddBit P (3*k) = oddBit P k ∧ oddBit P (3*k+2) = oddBit P k := by
  obtain ⟨ha,hb⟩ := h.copies hP hl (by omega)
  have hc := (h.copies hP (k := 2*k) (by omega) (by omega)).1
  have hd := (h.copies hP (k := 4*k) (by omega) (by omega)).2
  have he := (h.copies hP (k := 3*k) (by omega) (by omega)).2
  have hf := (h.copies hP (k := 6*k+1) (by omega) (by omega)).1
  constructor
  · rw [← he,show 2*(3*k)+1 = 6*k+1 by omega,← hf,
      show 2*(6*k+1) = 3*(4*k)+2 by omega,hP.third_bit,hd,
      show 4*k = 2*(2*k) by omega,hc,ha]
  · rw [hP.third_bit,hb]

theorem QuietBand.halve (h : QuietBand P M) (hP : OrbitInvariant P) {x : ℕ}
    (hl : M-1 ≤ x/2) (hu : x/2 < 12*M) : oddBit P x = oddBit P (x/2) := by
  obtain ⟨he,ho⟩ := h.copies hP hl hu
  rcases Nat.mod_two_eq_zero_or_one x with hx|hx
  · rwa [show 2*(x/2) = x by omega] at he
  · rwa [show 2*(x/2)+1 = x by omega] at ho

theorem QuietBand.move_boundary (h : QuietBand P M) (hP : OrbitInvariant P)
    (hm : 2 ≤ M) {n : ℕ} (hl : M ≤ n) (hu : n < 2*M)
    (hn : oddBit P (n-1) ≠ oddBit P n) :
    ∃ z, M ≤ z ∧ z < 2*M ∧ oddBit P (z-1) ≠ oddBit P z ∧
      (3*n = 2*z ∨ 3*n = 4*z) := by
  have ht : oddBit P (3*n-1) ≠ oddBit P (3*n) := by
    rw [show 3*n-1 = 3*(n-1)+2 by omega,(h.triples hP (k := n-1) (by omega) (by omega)).2,
      (h.triples hP (k := n) (by omega) hu).1]
    exact hn
  rw [h.halve hP (x := 3*n-1) (by omega) (by omega),
    h.halve hP (x := 3*n) (by omega) (by omega)] at ht
  by_cases hh : 3*n < 4*M
  · have hne : (3*n-1)/2 ≠ 3*n/2 := fun he => ht (congrArg _ he)
    exact ⟨3*n/2,by omega,by omega,by rwa [show 3*n/2-1 = (3*n-1)/2 by omega],
      Or.inl (by omega)⟩
  · rw [h.halve hP (x := (3*n-1)/2) (by omega) (by omega),
      h.halve hP (x := 3*n/2) (by omega) (by omega)] at ht
    have hne : (3*n-1)/2/2 ≠ 3*n/2/2 := fun he => ht (congrArg _ he)
    exact ⟨3*n/2/2,by omega,by omega,by rwa [show 3*n/2/2-1 = (3*n-1)/2/2 by omega],
      Or.inr (by omega)⟩

theorem QuietBand.boundary_divisible (h : QuietBand P M) (hP : OrbitInvariant P)
    (hm : 2 ≤ M) (r : ℕ) {n : ℕ} (hl : M ≤ n) (hu : n < 2*M)
    (hn : oddBit P (n-1) ≠ oddBit P n) : 2^r ∣ n := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    obtain ⟨z,hz,hz',hd,he⟩ := h.move_boundary hP hm hl hu hn
    have hdiv := ih hz hz' hd
    apply ((show Nat.Coprime 2 3 by decide).pow_left (r+1)).dvd_of_dvd_mul_left
    rw [pow_succ']
    rcases he with he|he
    · rw [he]; exact Nat.mul_dvd_mul_left _ hdiv
    · rw [he]; exact Nat.mul_dvd_mul (by decide : 2 ∣ 4) hdiv

theorem QuietBand.flat (h : QuietBand P M) (hP : OrbitInvariant P)
    (hm : 2 ≤ M) {n : ℕ} (hl : M ≤ n) (hu : n < 2*M) :
    oddBit P n = oddBit P M := by
  induction n, hl using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have he : oddBit P n = oddBit P (n+1) := by
      by_contra hne
      have hd := h.boundary_divisible hP hm (n+1) (by omega) hu hne
      exact (Nat.lt_pow_self (by decide : 1 < 2)).not_ge (Nat.le_of_dvd (by omega) hd)
    exact he.symm.trans (ih (by omega))

end FormalDerivativeCollatz
