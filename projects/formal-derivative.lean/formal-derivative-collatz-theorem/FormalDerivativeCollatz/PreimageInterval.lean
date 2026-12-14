import FormalDerivativeCollatz.OddPreimages
import FormalDerivativeCollatz.OrdinaryResidue

/-! For fixed odd and even step counts all the constructed preimages lie
in one interval of width at most 2^s / 3^r, independent of the target. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 700000

structure PreimageInterval (y r s x : ℕ) : Prop where
  odd : Odd x
  unit : x % 3 ≠ 0
  low : 2*r ≤ s
  high : s ≤ 7*r
  left : 2^s * (y-1) ≤ 3^r * (x-1)
  right : 3^r * x ≤ 2^s * y
  endpoint : ordinary^[s+r] x = y
  floor : ∀ j ≤ s+r, y ≤ ordinary^[j] x
  count : ordinaryOdds (s+r) x = r

variable {x y z a r s : ℕ}

theorem ordinaryOdds_concat (x b c : ℕ) :
    ordinaryOdds (b+c) x = ordinaryOdds b x + ordinaryOdds c (ordinary^[b] x) := by
  unfold ordinaryOdds
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [add_comm b,iterate_add_apply]

private theorem even_run_count (n k : ℕ) : ordinaryOdds k (2^k*n) = 0 := by
  induction k with
  | zero => simp [ordinaryOdds]
  | succ k ih =>
    rw [pow_succ',mul_assoc,add_comm k,ordinaryOdds_concat,iterate_one]
    have h : ordinary (2*(2^k*n)) = 2^k*n := by simp [ordinary]
    rw [h,ih]
    simp [ordinaryOdds]

theorem OddPreimage.ordinary_count (h : OddPreimage x y a) : ordinaryOdds (a+1) x = 1 := by
  rw [add_comm,ordinaryOdds_concat,iterate_one,
    show ordinary x = 2^a * y by simp [ordinary,Nat.odd_iff.mp h.odd,h.step],even_run_count]
  simp [ordinaryOdds,Nat.odd_iff.mp h.odd]

theorem PreimageInterval.self (hy : Odd y) (hu : y % 3 ≠ 0) : PreimageInterval y 0 0 y := by
  refine ⟨hy,hu,by simp,by simp,by simp,by simp,rfl,?_,by simp [ordinaryOdds]⟩
  intro j hj
  rw [show j = 0 by omega]
  exact le_rfl

theorem PreimageInterval.prepend (t : PreimageInterval y r s x) (h : OddPreimage z x a) :
    PreimageInterval y (r+1) (a+s) z := by
  have hl := h.lo
  have hu := h.hi
  have hor := t.low
  have hsr := t.high
  have ht : a+s+(r+1) = a+1+(s+r) := by omega
  obtain ⟨he,hf⟩ := h.ordinary_path
  refine ⟨h.odd,h.unit,by omega,by omega,?_,?_,?_,?_,?_⟩
  · have hm : 2^a * (x-1) ≤ 3 * (z-1) := by
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hl
      rw [Nat.mul_sub,Nat.mul_one,h.step]
      omega
    calc
      _ = 2^a * (2^s * (y-1)) := by rw [pow_add,mul_assoc]
      _ ≤ 2^a * (3^r * (x-1)) := Nat.mul_le_mul_left _ t.left
      _ = 3^r * (2^a * (x-1)) := by ac_rfl
      _ ≤ 3^r * (3 * (z-1)) := Nat.mul_le_mul_left _ hm
      _ = _ := by rw [pow_succ,mul_assoc]
  · calc
      _ = 3^r * (3*z) := by rw [pow_succ,mul_assoc]
      _ ≤ 3^r * (2^a*x) := Nat.mul_le_mul_left _ (by rw [h.step]; omega)
      _ = 2^a * (3^r*x) := by ac_rfl
      _ ≤ 2^a * (2^s*y) := Nat.mul_le_mul_left _ t.right
      _ = _ := by rw [pow_add,mul_assoc]
  · rw [ht,add_comm,iterate_add_apply,he,t.endpoint]
  · intro j hj
    by_cases hb : j ≤ a+1
    · exact (t.floor 0 (by omega)).trans (hf j hb)
    · rw [← Nat.sub_add_cancel (by omega : a+1 ≤ j),iterate_add_apply,he]
      exact t.floor _ (by omega)
  · rw [ht,ordinaryOdds_concat,he,t.count,h.ordinary_count,add_comm]

end FormalDerivativeCollatz
