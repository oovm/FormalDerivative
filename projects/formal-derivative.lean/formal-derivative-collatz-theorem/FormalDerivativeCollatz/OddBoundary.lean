import FormalDerivativeCollatz.RelativeWindows

/-! The two edges out of odd index k read discrepancies at consecutive
integers in the pairs indexed by k and by 2*k+1. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false

noncomputable def orbitBit (P : ℕ → Prop) (n : ℕ) : ℝ := by
  classical
  exact if P n then 1 else 0

noncomputable def oddBit (P : ℕ → Prop) (k : ℕ) : ℝ := orbitBit P (2*k+1)

noncomputable def pairJump (P : ℕ → Prop) (k : ℕ) : ℝ :=
  orbitBit P (3*k+1) - orbitBit P (3*k+2)

variable {P : ℕ → Prop}

theorem orbitBit_eq_iff {x y : ℕ} : orbitBit P x = orbitBit P y ↔ (P x ↔ P y) := by
  classical
  by_cases hx : P x <;> by_cases hy : P y <;> simp [orbitBit,hx,hy]

theorem OrbitInvariant.double_bit (hP : OrbitInvariant P) (n : ℕ) :
    orbitBit P (2*n) = orbitBit P n := by
  apply orbitBit_eq_iff.mpr
  simpa [ordinary] using (hP (2*n)).symm

theorem OrbitInvariant.odd_bit (hP : OrbitInvariant P) (k : ℕ) :
    oddBit P k = orbitBit P (3*k+2) := by
  have h : ordinary (2*k+1) = 2*(3*k+2) := by simp [ordinary]; omega
  unfold oddBit
  exact (orbitBit_eq_iff.mpr ((hP _).symm.trans (iff_of_eq (congrArg P h)))).trans
    (hP.double_bit _)

theorem OrbitInvariant.left_bit (hP : OrbitInvariant P) (k : ℕ) :
    oddBit P (2*k) = orbitBit P (3*k+1) := by
  rw [hP.odd_bit,show 3*(2*k)+2 = 2*(3*k+1) by omega,hP.double_bit]

theorem OrbitInvariant.left_jump (hP : OrbitInvariant P) (k : ℕ) :
    oddBit P (2*k) - oddBit P k = pairJump P k := by
  rw [hP.left_bit,hP.odd_bit,pairJump]

theorem OrbitInvariant.right_jump (hP : OrbitInvariant P) (k : ℕ) :
    oddBit P (2*k+1) - oddBit P k = -pairJump P (2*k+1) := by
  rw [hP.odd_bit,hP.odd_bit,pairJump,show 3*(2*k+1)+1 = 2*(3*k+2) by omega,
    hP.double_bit,neg_sub]

theorem OrbitInvariant.third_bit (hP : OrbitInvariant P) (k : ℕ) :
    oddBit P (3*k+2) = oddBit P (2*k+1) := by
  rw [hP.odd_bit (2*k+1)]
  unfold oddBit
  rw [show 2*(3*k+2)+1 = 3*(2*k+1)+2 by omega]

theorem OrbitInvariant.constant_of_zero_jumps (hP : OrbitInvariant P)
    (h : ∀ k, pairJump P k = 0) {n : ℕ} (hn : 0 < n) : P n ↔ P 1 := by
  have hall (k : ℕ) : oddBit P k = oddBit P 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k = 0
      · rw [hk]
      have hi := ih (k/2) (by omega)
      rcases Nat.mod_two_eq_zero_or_one k with he|he
      · have hj := hP.left_jump (k/2)
        rw [show 2*(k/2) = k by omega,h] at hj
        exact (sub_eq_zero.mp hj).trans hi
      · have hj := hP.right_jump (k/2)
        rw [show 2*(k/2)+1 = k by omega,h,neg_zero] at hj
        exact (sub_eq_zero.mp hj).trans hi
  obtain ⟨b,x,⟨k,rfl⟩,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hh := hP.iterates (2^b*(2*k+1)) b
  rw [ordinary_even_run] at hh
  exact hh.symm.trans (orbitBit_eq_iff.mp (hall k))

theorem integerCollatz_iff_zero_pair_jumps :
    IntegerCollatz ↔ ∀ k, pairJump MissesOne k = 0 := by
  constructor
  · intro h k
    rw [pairJump,sub_eq_zero,orbitBit_eq_iff]
    exact iff_of_false (fun h' => h' (h _ (by omega))) (fun h' => h' (h _ (by omega)))
  · intro h n hn
    by_contra hm
    exact (missesOne_invariant.constant_of_zero_jumps h hn).mp hm ⟨0,rfl⟩

end FormalDerivativeCollatz
