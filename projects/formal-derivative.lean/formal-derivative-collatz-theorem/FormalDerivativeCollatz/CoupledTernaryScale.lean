import FormalDerivativeCollatz.CoupledTernaryMean

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1000000

/-- 在真实轨道上用下界 64 吸收每一次加一。只要纪录尚未超出给定高度，
起点的影响和加一的影响之和仍受这个高度控制。 -/
theorem record_height_bound {x t K : ℕ} (hf : ∀ j < t, 64 ≤ shortcut^[j] x)
    (he : 8*oddSteps t x ≤ 5*t + K) :
    (shortcut^[t] x)^5 ≤ 2^K * x^5 := by
  let b := oddSteps t x
  have hb : 64^b * (2^t * shortcut^[t] x) ≤ 193^b * x := shortcut_floor_bound 64 t x hf
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (64^5)^b * 2^(5*t) by positivity)
  calc
    _ = (64^b * (2^t * shortcut^[t] x))^5 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 5 b, mul_comm 5 t]
      ring
    _ ≤ (193^b * x)^5 := Nat.pow_le_pow_left hb _
    _ = (193^5)^b * x^5 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b 5]
    _ ≤ (64^5 * 2^8)^b * x^5 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = (64^5)^b * (2^(8*b) * x^5) := by rw [mul_pow, pow_mul 2 8, mul_assoc]
    _ ≤ (64^5)^b * (2^(5*t+K) * x^5) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he))
    _ = _ := by rw [pow_add]; ring

/-- 对任意给定正输入，在其二进长度以上的尺度上，若始终未归，
则在规定时段内一定越过给定纪录。不要求起点是最小反例。 -/
theorem miss_crosses_record {x m : ℕ} (hx : 0 < x) (hm : 0 < m)
    (hu : x ≤ 2^m) (hn : ¬HitsOne x) :
    5*(2064*m) + 33*m < 8*oddSteps (2064*m) x := by
  have hf (j : ℕ) : 64 ≤ shortcut^[j] x :=
    le_of_not_gt fun h => hn ((hits_shortcut x j).mpr (small_hits (shortcut_pos_iterate hx j) h))
  let b := oddSteps (2064*m) x
  have hb : 64^b * (2^(2064*m) * shortcut^[2064*m] x) ≤ 193^b * x :=
    shortcut_floor_bound 64 _ _ (fun j _ => hf j)
  by_contra! he
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show b ≤ 1295*m by unfold b; omega)
  apply lt_irrefl (64^(1295*m) * 2^(2064*m))
  calc
    _ = 64^a * (64^b * 2^(2064*m)) := by rw [ha, pow_add]; ring
    _ ≤ 193^a * (193^b * x) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) a)
        ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (shortcut_pos_iterate hx _))).trans hb)
    _ = (193^1295)^m * x := by rw [← pow_mul, ha, pow_add]; ring
    _ ≤ (193^1295 * 2)^m := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hu
    _ < (64^1295 * 2^2064)^m := Nat.pow_lt_pow_left (by decide +kernel) hm.ne'
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

/-- 在首次越过前，整数本身小于所取三进模数。 -/
theorem before_record_lt_modulus {x t m : ℕ} (hm : 0 < m) (hu : x ≤ 2^m)
    (hf : ∀ j < t, 64 ≤ shortcut^[j] x) (he : 8*oddSteps t x ≤ 5*t + 33*m) :
    shortcut^[t] x < 3^(5*m) := by
  have hh : (shortcut^[t] x)^5 < (3^(5*m))^5 := by
    calc
      _ ≤ 2^(33*m) * x^5 := record_height_bound hf he
      _ ≤ 2^(33*m) * (2^m)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
      _ = (2^38)^m := by rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; omega
      _ < (3^25)^m := Nat.pow_lt_pow_left (by decide) hm.ne'
      _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; omega
  exact lt_of_not_ge fun h => hh.not_ge (Nat.pow_le_pow_left h _)

end FormalDerivativeCollatz.Coupling
