import FormalDerivativeCollatz.CoupledRows

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Relate one actual digit to the two abstract successors. -/
private theorem child {k : ℕ}
    (ih : ∀ (x y p d : ℕ) (e : ℤ), (y:ℤ) = 3^d*x+e →
      rows k x y p (p+d) = (2:ℝ)^k * survival k (d,e))
    (x y p d : ℕ) (e : ℤ) (he : (y:ℤ) = 3^d*x+e) :
    advance k x y p (p+d) = (2:ℝ)^k *
      survival k (if x%2 = 0 then left (d,e) else right (d,e)) := by
  have hpar := shifted_gap_parity he
  unfold advance
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · have hu := shortcut_even_linear hx
    by_cases ho : e%2 = 0
    · have hy : y%2 = 0 := by omega
      simp only [left,hx,hy,ho,ite_true,add_zero]
      apply ih
      have h := congrArg (fun a : ℤ => 3^d*a) hu
      have h' := shortcut_even_linear hy
      change (shortcut y:ℤ) = (3:ℤ)^d*shortcut x + e/2
      linarith only [he,h,h',show 2*(e/2) = e by omega]
    · have hy : y%2 = 1 := by omega
      simp only [left,hx,hy,ho,ite_true,ite_false,add_zero,add_assoc p d 1]
      apply ih
      have h := congrArg (fun a : ℤ => 3^d*a) hu
      rw [pow_succ (3:ℤ)]
      linarith only [he,h,shortcut_odd_linear hy,show 2*((3*e+1)/2) = 3*e+1 by omega]
  · have hu := shortcut_odd_linear hx
    have hodd : (3:ℤ)^d%2 = 1 := by exact_mod_cast Nat.odd_iff.mp ((by decide : Odd 3).pow (n := d))
    by_cases ho : e%2 = 0
    · have hy : y%2 = 1 := by omega
      simp only [right,hx,hy,ho,ite_true,one_ne_zero,ite_false]
      rw [show p+d+1 = p+1+d by omega]
      apply ih
      have h := congrArg (fun a : ℤ => 3^d*a) hu
      linarith only [he,h,shortcut_odd_linear hy,
        show 2*((3*e+1-3^d)/2) = 3*e+1-3^d by omega]
    · have hy : y%2 = 0 := by omega
      cases d with
      | zero =>
        simp only [right,hx,hy,ho,one_ne_zero,ite_false,add_zero]
        rw [rows_symm]
        apply ih
        simp only [pow_zero,one_mul] at he
        rw [pow_one]
        linarith only [he,hu,shortcut_even_linear hy,show 2*((1-3*e)/2) = 1-3*e by omega]
      | succ d =>
        simp only [right,hx,hy,ho,one_ne_zero,ite_false,add_zero]
        rw [show p+(d+1) = p+1+d by omega]
        apply ih
        have h := congrArg (fun a : ℤ => 3^d*a) hu
        have h₁ : (3:ℤ)^d%2 = 1 := by exact_mod_cast Nat.odd_iff.mp ((by decide : Odd 3).pow (n := d))
        rw [pow_succ (3:ℤ)] at he
        linarith only [he,h,shortcut_even_linear hy,show 2*((e-3^d)/2) = e-3^d by omega]

theorem rows_exact (k x y p d : ℕ) (e : ℤ) (he : (y:ℤ) = 3^d*x+e) :
    rows k x y p (p+d) = (2:ℝ)^k * survival k (d,e) := by
  induction k generalizing x y p d e with
  | zero =>
    simp only [rows,pow_zero,range_one,sum_singleton,mul_zero,add_zero,failure,
      iterate_zero_apply,oddSteps,one_mul,survival,Prod.mk.injEq]
    by_cases hd : d = 0
    · subst d
      simp only [pow_zero,one_mul] at he
      split <;> split <;> first | rfl | omega
    · simp [hd]
  | succ k ih =>
    have hh : ((y+3^(p+d):ℕ):ℤ) = 3^d*((x+3^p:ℕ):ℤ)+e := by
      push_cast
      rw [he,pow_add]
      ring
    have ho := Nat.odd_iff.mp ((by decide : Odd 3).pow (n := p))
    rw [rows_split,child ih x y p d e he,child ih _ _ p d e hh,survival,pow_succ]
    rcases Nat.mod_two_eq_zero_or_one x with hx|hx
    · rw [ite_eq_left hx,ite_eq_right (by omega : (x+3^p)%2 ≠ 0)]
      ring
    · rw [ite_eq_right (by omega : x%2 ≠ 0),ite_eq_left (by omega : (x+3^p)%2 = 0)]
      ring

theorem pair_exact (k a i : ℕ) :
    (∑ t ∈ range (2^k), failure k (a+t) (a+t+i) 0 0) =
      (2:ℝ)^k * survival k (0,(i:ℤ)) := by
  have h := rows_exact k a (a+i) 0 0 i (by simp)
  simpa only [rows,pow_zero,one_mul,add_zero,add_right_comm a i] using h

end FormalDerivativeCollatz.Coupling
