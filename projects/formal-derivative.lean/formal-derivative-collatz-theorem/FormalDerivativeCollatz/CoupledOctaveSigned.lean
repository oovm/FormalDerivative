import FormalDerivativeCollatz.CoupledOctaveCount

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

theorem octave_jump (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1) :
    Octave P x ↔ pairJump P (2*x) = -1 := by
  classical
  have h := hp.left_jump (2*x)
  rw [← h,oddBit,oddBit,show 2*(2*(2*x))+1 = 8*x+1 by omega,
    show 2*(2*x)+1 = 4*x+1 by omega,← orbitBit_eq_iff.mpr (affine_lift hp hx)]
  by_cases ha : P x <;> by_cases hb : P (8*x+1) <;> norm_num [Octave,orbitBit,ha,hb]

theorem isolated_jump (hp : OrbitInvariant P) {k : ℕ} (hi : IsolatedOpposite P k) :
    (k%2 = 0 ∧ pairJump P (k/2) = -1) ∨ (k%2 = 1 ∧ pairJump P k = 1) := by
  classical
  obtain ⟨ha,hb,hc⟩ := hi
  rcases Nat.mod_two_eq_zero_or_one k with he|he
  · refine .inl ⟨he,?_⟩
    rw [← hp.right_even,show 2*(k/2) = k by omega,edgeRight,oddBit]
    norm_num [orbitBit,hb,hc]
  · refine .inr ⟨he,?_⟩
    have h := hp.left_odd (k/2)
    rw [show 2*(k/2)+1 = k by omega,edgeLeft,oddBit] at h
    have h' : orbitBit P (2*k+1) - orbitBit P k = -1 := by norm_num [orbitBit,ha,hb]
    linarith

def newCell (P : ℕ → Prop) (k : ℕ) : Prop :=
  IsolatedOpposite P k ∨ IsolatedOpposite (fun n => ¬ P n) k

theorem new_cell_jump (hp : OrbitInvariant P) {k : ℕ} (hi : newCell P k) :
    (k%2 = 0 ∧ pairJump P (k/2) ≠ 0) ∨ (k%2 = 1 ∧ pairJump P k ≠ 0) := by
  classical
  have neg (n : ℕ) : pairJump (fun i => ¬ P i) n = -pairJump P n := by
    by_cases ha : P (3*n+1) <;> by_cases hb : P (3*n+2) <;> norm_num [pairJump,orbitBit,ha,hb]
  rcases hi with hi|hi
  · rcases isolated_jump hp hi with ⟨h,h'⟩|⟨h,h'⟩
    · exact .inl ⟨h,by rw [h']; norm_num⟩
    · exact .inr ⟨h,by rw [h']; norm_num⟩
  · rcases isolated_jump (P := fun i => ¬ P i) (fun n => not_congr (hp n)) hi with
      ⟨h,h'⟩|⟨h,h'⟩
    · rw [neg] at h'
      exact .inl ⟨h,by linarith⟩
    · rw [neg] at h'
      exact .inr ⟨h,by linarith⟩

theorem added_variation (hp : OrbitInvariant P) (N : ℕ) :
    bitVariation P (2*N) - bitVariation P N =
      2 * ∑ k ∈ range N, orbitBit (newCell P) k := by
  classical
  rw [bitVariation,split_pairs_sum,bitVariation,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [show 2*k+1+1 = 2*(k+1) by omega,hp.double_bit,hp.double_bit]
  by_cases ha : P k <;> by_cases hb : P (2*k+1) <;> by_cases hc : P (k+1) <;>
    norm_num [orbitBit,newCell,IsolatedOpposite,ha,hb,hc]

theorem collatz_iff_signed_quarter : IntegerCollatz ↔
    ∀ t, pairJump HitsOne (4*t+2) ≠ -1 := by
  rw [collatz_iff_octave]
  constructor
  · intro h t hh
    rw [show 4*t+2 = 2*(2*t+1) by omega] at hh
    obtain ⟨ha,hb⟩ := (octave_jump hit_invariant (by omega : (2*t+1)%2 = 1)).mpr hh
    exact hb (h _ (by omega) ha)
  · intro h x hx ha
    by_contra hb
    apply h (x/2)
    rw [show 4*(x/2)+2 = 2*x by omega]
    exact (octave_jump hit_invariant hx).mp ⟨ha,hb⟩

end FormalDerivativeCollatz.Coupling
