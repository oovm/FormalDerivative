import FormalDerivativeCollatz.CoupledShadowDelay

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The two paths have the same input parity whenever their sum is even. -/
theorem shadow_sum_step {x d : ℕ} (hd : 0 < d) (h : 2 ∣ x+d) :
    2*(shortcut x+shadowNext d) = 3^(x%2)*(x+d) ∧ 0 < shadowNext d := by
  have hh := twice_shortcut x
  unfold shadowNext
  rcases Nat.mod_two_eq_zero_or_one x with hx|hx <;>
    rw [hx] at hh ⊢ <;> split <;> norm_num at * <;> omega

theorem shadow_sum_tail {x d k : ℕ} (hd : 0 < d) (h : 2^k ∣ x+d)
    (i : ℕ) (hi : i ≤ k) :
    0 < shadowNext^[i] d ∧ 2^(k-i) ∣ shortcut^[i] x + shadowNext^[i] d := by
  induction i with
  | zero => simpa using And.intro hd h
  | succ i ih =>
    obtain ⟨hp,hh⟩ := ih (by omega)
    rw [show k-i = k-(i+1)+1 by omega,pow_succ'] at hh
    obtain ⟨he,hq⟩ := shadow_sum_step hp ((dvd_mul_right _ _).trans hh)
    rw [iterate_succ_apply',iterate_succ_apply']
    refine ⟨hq,Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) ?_⟩
    rw [he]
    exact dvd_mul_of_dvd_right hh _

theorem shadow_pair_injective {x y d k : ℕ} (hd : 0 < d)
    (hx : 2^k ∣ x+d) (hy : 2^k ∣ y+d)
    (he : shortcut^[k] x = shortcut^[k] y) : x = y := by
  induction k with
  | zero => exact he
  | succ k ih =>
    obtain ⟨_,hh⟩ := shadow_sum_tail hd hx k (by omega)
    obtain ⟨_,hg⟩ := shadow_sum_tail hd hy k (by omega)
    rw [Nat.add_sub_cancel_left,pow_one] at hh hg
    have hp : shortcut^[k] x % 2 = shortcut^[k] y % 2 := by omega
    have ha := twice_shortcut (shortcut^[k] x)
    have hb := twice_shortcut (shortcut^[k] y)
    rw [iterate_succ_apply',iterate_succ_apply'] at he
    rw [he,hp,hb] at ha
    exact ih ((pow_dvd_pow _ (by omega : k ≤ k+1)).trans hx)
      ((pow_dvd_pow _ (by omega : k ≤ k+1)).trans hy)
      (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel ha.symm))

end FormalDerivativeCollatz.Coupling
