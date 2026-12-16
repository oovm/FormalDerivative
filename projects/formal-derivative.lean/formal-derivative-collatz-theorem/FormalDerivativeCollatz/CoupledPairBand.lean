import FormalDerivativeCollatz.CoupledPairReturn
import FormalDerivativeCollatz.MinimumHeight

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ}

/-- One common denominator bounds all marked contributions of an
    actual prefix, independently of its intermediate valuations. -/
theorem pair_prefix_cap (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (k P : ℕ) (hp : 2^(∑ t ∈ range k, a t) ≤ P) :
    2^(∑ t ∈ range k, a t)*x k + P ≤ 3^k*(x 0+P) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_add] at hp ⊢
    have hl : 2^(∑ t ∈ range k, a t) ≤ P :=
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hp
    rw [mul_assoc,h k,pow_succ',mul_assoc]
    linarith only [ih hl,hl]

/-- The two-step window begins at j; the close return is at j+1.
    The pure multiplier is forced into a fixed interval as soon as
    the initial input exceeds the explicit bound. -/
theorem pair_return_band (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) {j : ℕ} (hj : 0 < j)
    (hl : ∀ k, 0 < k → k ≤ j+1 → x 0 < x k)
    (hg : lagLevel x 0 2 < lagLevel x j 2)
    (hx : 3^(j+1)*(3^(j+1)+1) < x 0) :
    4*2^(∑ t ∈ range j, a t) < 3*3^j ∧
    5*3^j < 7*2^(∑ t ∈ range j, a t) := by
  have ha := pair_rise_one h ho (i := 0) (hl 1 (by decide) (by omega))
  have hu := hl j hj (by omega)
  have hv := hl (j+1) (by omega) le_rfl
  have he := ((pair_gain_return h ho ha hu.le hv.le).mp hg).1
  have ht := (pair_gain_test h ho 0 j).mp hg
  rw [ha,he] at ht
  have hq : 5*x j < 7*x 0 := by omega
  have hn : 0 < x 0 := by omega
  constructor
  · let p := 2^(∑ t ∈ range (j+1), a t)
    let q := 3^(j+1)
    have hb : p*x (j+1)+p ≤ q*(x 0+p) := pair_prefix_cap h (j+1) p le_rfl
    have hlt : p < q := by
      by_contra! hge
      have hne : p ≠ q := by
        have heven : p % 2 = 0 := by
          simp only [p,sum_range_succ,he,pow_add]
          omega
        have hodd : q % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
        omega
      have hh : q+1 ≤ p := by omega
      have hhx : q*(q+1) < x 0 := hx
      have hxq : q ≤ x 0 := by nlinarith only [hhx]
      have hf : (q+1)*x 0 + p*q ≤ p*x 0 + (q+1)*q := by
        have hh' := Nat.mul_le_mul_right (x 0-q) hh
        rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at hh'
        have hu' := Nat.mul_le_mul_left (q+1) hxq
        have hv' := Nat.mul_le_mul_left p hxq
        omega
      nlinarith only [hf,hhx,hb,Nat.mul_le_mul_left p hv.le]
    unfold p q at hlt
    rw [sum_range_succ,he,pow_add,pow_succ' (3:ℕ),mul_comm _ (2^2)] at hlt
    exact hlt
  · apply lt_of_mul_lt_mul_right _ hn.le
    calc
      _ = 5*(3^j*x 0) := by ring
      _ ≤ 5*(2^(∑ t ∈ range j, a t)*x j) := Nat.mul_le_mul_left 5 (prefix_input_bound h j)
      _ = 2^(∑ t ∈ range j, a t)*(5*x j) := by ring
      _ < 2^(∑ t ∈ range j, a t)*(7*x 0) := Nat.mul_lt_mul_of_pos_left hq (by positivity)
      _ = _ := by ring

end FormalDerivativeCollatz.Coupling
