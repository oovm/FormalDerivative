import FormalDerivativeCollatz.FineCenter
import FormalDerivativeCollatz.RunPotential

/-! 比较细时钟的两条真实轨道。匹配时消去加一项，未匹配时只用统一高度上界。 -/
namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem fine_word_gap {n m t : ℕ}
    (hw : ∀ i < t, shortcut^[i] n % 2 = shortcut^[i] m % 2) :
    2^t ∣ m-n := by
  obtain ⟨ho,hb⟩ := fine_same_word hw
  have he := fine_affine t n
  rw [ho,hb] at he
  have hd : 2^t ∣ 3 ^ oddSteps t m * (m-n) := by
    refine ⟨shortcut^[t] m - shortcut^[t] n, ?_⟩
    rw [Nat.mul_sub, Nat.mul_sub, fine_affine t m, he]
    omega
  exact (((show Nat.Coprime 2 3 by decide).pow_left t).pow_right _).dvd_of_dvd_mul_left hd

theorem fine_height_shift (n i : ℕ) :
    2^i * (shortcut^[i] n + 1) ≤ 3^i * (n+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hs : 2 * (shortcut (shortcut^[i] n) + 1) ≤ 3 * (shortcut^[i] n + 1) := by
      rw [mul_add, twice_shortcut]
      rcases Nat.mod_two_eq_zero_or_one (shortcut^[i] n) with h|h <;> rw [h] <;>
        norm_num <;> omega
    rw [iterate_succ_apply', pow_succ, pow_succ' 3, mul_assoc, mul_assoc]
    exact (Nat.mul_le_mul_left _ hs).trans (by
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left 3 ih)

theorem fine_match_height {n m i t : ℕ}
    (hne : shortcut^[i] n ≠ shortcut^[i] m)
    (hw : ∀ k < t, shortcut^[i+k] n % 2 = shortcut^[i+k] m % 2) :
    2^(i+t) ≤ 3^i * (max n m + 1) := by
  have h : ∀ k < t, shortcut^[k] (shortcut^[i] n) % 2 =
      shortcut^[k] (shortcut^[i] m) % 2 := by
    intro k hk
    simpa only [Nat.add_comm i k, iterate_add_apply] using hw k hk
  rw [pow_add]
  rcases lt_or_gt_of_ne hne with hl|hl
  · have hg := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (fine_word_gap h)
    exact (Nat.mul_le_mul_left _ (show 2^t ≤ shortcut^[i] m + 1 by omega)).trans
      ((fine_height_shift m i).trans (Nat.mul_le_mul_left _ (by omega)))
  · have hg := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (fine_word_gap (fun k hk => (h k hk).symm))
    exact (Nat.mul_le_mul_left _ (show 2^t ≤ shortcut^[i] n + 1 by omega)).trans
      ((fine_height_shift n i).trans (Nat.mul_le_mul_left _ (by omega)))

end FormalDerivativeCollatz
