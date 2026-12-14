import FormalDerivativeCollatz.SubunitOffset
import FormalDerivativeCollatz.CrossingFamily
import FormalDerivativeCollatz.PrefixStability
import Mathlib.Algebra.Order.Floor.Semifield

/-! A small offset is also sufficient. Recover the whole orbit up to the
specified clock from either of the two possible remainders. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem prefix_nat_fraction (y d j : ℕ) :
    dyadicPrefix ((y:ℝ)/d) j = 2^j*y/d := by
  rw [dyadicPrefix, ← mul_div_assoc, ← Nat.floor_div_eq_div (K := ℝ) (2^j*y) d]
  push_cast
  rfl

private theorem exact_one_odd {j y n : ℕ} (hj : 2 ≤ j)
    (h : 2^j*y+2 = 3*(n+1) ∨ 2^j*y+1 = 3*(n+1)) :
    shortcut^[j] n = y ∧ oddSteps j n = 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add, mul_assoc] at h
  norm_num at h
  have ht := twice_shortcut n
  rw [add_comm 2 k,iterate_add_apply,add_comm k 2,oddSteps_concat]
  rcases h with h|h
  · have ho : n%2 = 1 := by omega
    rw [ho] at ht
    have hx : shortcut n = 2*(2^k*y) := by omega
    have he : shortcut (shortcut n) = 2^k*y := by rw [hx]; simp [shortcut]
    have hn : shortcut n%2 = 0 := by omega
    simp [iterate_succ_apply,he,shortcut_even_run,oddSteps,ho,hn,oddSteps_even_run]
  · have ho : n%2 = 0 := by omega
    rw [ho] at ht
    have ht' := twice_shortcut (shortcut n)
    have hn : shortcut n%2 = 1 := by omega
    rw [hn] at ht'
    have he : shortcut (shortcut n) = 2^k*y := by omega
    simp [iterate_succ_apply,he,shortcut_even_run,oddSteps,ho,hn,oddSteps_even_run]

theorem exact_shortcut_of_complement {j y n r : ℕ} (hj : r+2 ≤ j)
    (h : 2^j*y+2^(r+1) = 3^(r+1)*(n+1) ∨ 2^j*y+2^r = 3^(r+1)*(n+1)) :
    shortcut^[j] n = y ∧ oddSteps j n = r+1 := by
  induction r generalizing j n with
  | zero => exact exact_one_odd hj (by simpa using h)
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [pow_succ' 2 j,mul_assoc,pow_succ' 2 (r+1),pow_succ' 2 r] at h
      have hp := Nat.odd_iff.mp (show Odd (3^(r+1+1) : ℕ) from (by decide : Odd 3).pow)
      have he : (3^(r+1+1)*(n+1))%2 = 0 := by omega
      rw [Nat.mul_mod,hp,one_mul,Nat.mod_mod] at he
      have ho : n%2 = 1 := by omega
      have hs : 3*(n+1) = 2*(shortcut n+1) := by
        have ht := twice_shortcut n
        rw [ho] at ht
        omega
      rw [pow_succ 3 (r+1),mul_assoc _ 3,hs,mul_left_comm (3^(r+1)) 2] at h
      obtain ⟨hx,hc⟩ := ih (n := shortcut n) (j := j) (by omega) (by
        rw [pow_succ' 2 r]
        omega)
      rw [iterate_succ_apply,oddSteps_head,ho,hx,hc,add_comm 1]
      exact ⟨rfl,rfl⟩

def ReturnRemainder (r m : ℕ) : Prop :=
  m + 2^(r+1) = 3^(r+1) ∨ m + 2^r = 3^(r+1)

theorem triadic_return_iff {j y r : ℕ} (hj : r+2 ≤ j) :
    let n := dyadicPrefix ((y:ℝ)/↑(3^(r+1):ℕ)) j
    (shortcut^[j] n = y ∧ oddSteps j n = r+1) ↔
      ReturnRemainder r (2^j*y % 3^(r+1)) := by
  dsimp only
  rw [prefix_nat_fraction]
  have h := Nat.mod_add_div (2^j*y) (3^(r+1))
  unfold ReturnRemainder
  constructor
  · rintro ⟨hx,hc⟩
    have hf := fine_affine j (2^j*y / 3^(r+1))
    rw [hx,hc] at hf
    have hm : fineOffset j (2^j*y / 3^(r+1)) = 2^j*y % 3^(r+1) := by omega
    have hs := fineOffset_subunit (j := j) (n := 2^j*y / 3^(r+1))
    rw [hc,hm] at hs
    have := hs (Nat.mod_lt _ (by positivity))
    rw [pow_succ' 2 r] at this ⊢
    omega
  · intro he
    apply exact_shortcut_of_complement hj
    rw [mul_add,mul_one]
    omega

end FormalDerivativeCollatz
