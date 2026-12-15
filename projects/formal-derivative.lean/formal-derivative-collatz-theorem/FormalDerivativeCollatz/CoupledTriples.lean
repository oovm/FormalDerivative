import FormalDerivativeCollatz.CoupledPermanent
import FormalDerivativeCollatz.OddBoundary

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical
noncomputable section
variable {P : ℕ → Prop}

def dissent (P : ℕ → Prop) (x L : ℕ) : ℝ :=
  misses (fun y => P x ↔ P y) x L

theorem dissent_sample (P : ℕ → Prop) (x d l : ℕ) (hd : 2 ≤ d) :
    (∑ i ∈ range l, if ¬(P x ↔ P (x+(d*i+1))) then (1:ℝ) else 0) ≤
      dissent P x (d*l) := by
  let f := fun i => d*i+1
  have hin : Set.InjOn f (↑(range l) : Set ℕ) := by
    intro i _ j _ he
    unfold f at he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (Nat.add_right_cancel he)
  have hsub : (range l).image f ⊆ range (d*l) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have h := Nat.mul_le_mul_left d (show i+1 ≤ l from mem_range.mp hi)
    rw [Nat.mul_succ] at h
    unfold f
    exact mem_range.mpr (by omega)
  let g := fun t => if ¬(P x ↔ P (x+t)) then (1:ℝ) else 0
  unfold dissent
  rw [misses_sum]
  have h := sum_le_sum_of_subset_of_nonneg (f := g) hsub
    (fun i _ _ => by unfold g; split <;> norm_num)
  rw [sum_image hin] at h
  refine h.trans ?_
  apply sum_le_sum
  intro i _
  unfold g
  split_ifs <;> norm_num

theorem dyadic_color (hp : OrbitInvariant P) (x j : ℕ) : P (2^j*x) ↔ P x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact (orbitBit_eq_iff.mp (hp.double_bit _)).trans ih

/-- Opposite colors at x and 3x force genuine discrepancies for every
length, at every dyadic magnification, without a finite time cut-off. -/
theorem triple_dissent (hp : OrbitInvariant P) {x : ℕ} (hx : ¬(P x ↔ P (3*x)))
    (j l : ℕ) :
    (l:ℝ) ≤ dissent P (4*(2^j*x)) (4*l) + dissent P (3*(2^j*x)) (3*l) := by
  let u := 2^j*x
  have hu : P (4*u) ↔ P x := by
    rw [show 4*u = 2*(2*u) by omega]
    exact (orbitBit_eq_iff.mp (hp.double_bit _)).trans
      ((orbitBit_eq_iff.mp (hp.double_bit _)).trans (dyadic_color hp x j))
  have hv : P (3*u) ↔ P (3*x) := by
    rw [show 3*u = 2^j*(3*x) by unfold u; ring]
    exact dyadic_color hp (3*x) j
  refine le_trans ?_ (add_le_add (dissent_sample P (4*u) 4 l (by decide))
    (dissent_sample P (3*u) 3 l (by decide)))
  rw [← sum_add_distrib]
  conv_lhs => rw [show (l:ℝ) = ∑ _i ∈ range l, (1:ℝ) by simp]
  refine sum_le_sum fun i _ => ?_
  have he : P (4*u+(4*i+1)) ↔ P (3*u+(3*i+1)) := by
    rw [show 4*u+(4*i+1) = 2*(2*(u+i))+1 by omega,
      show 3*u+(3*i+1) = 3*(u+i)+1 by omega]
    exact orbitBit_eq_iff.mp (hp.left_bit (u+i))
  split_ifs <;> first | norm_num; done | tauto

theorem triple_obstruction (hp : OrbitInvariant P) {x : ℕ} (hx : ¬(P x ↔ P (3*x)))
    (j l : ℕ) :
    (4*l:ℝ)/7 ≤ dissent P (4*(2^j*x)) (4*l) ∨
    (3*l:ℝ)/7 ≤ dissent P (3*(2^j*x)) (3*l) := by
  have h := triple_dissent hp hx j l
  by_contra! hf
  linarith only [h,hf.1,hf.2]

end

end FormalDerivativeCollatz.Coupling
