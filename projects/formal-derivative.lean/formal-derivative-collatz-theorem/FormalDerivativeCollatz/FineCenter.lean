import FormalDerivativeCollatz.Shortcut

/-! 细时钟上的加一权重。相同奇偶词给出相同权重与输入偏导分子。 -/
namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false

def fineOffset : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n =>
    3 ^ (shortcut^[k] n % 2) * fineOffset k n + 2^k * (shortcut^[k] n % 2)

theorem fine_affine (k n : ℕ) :
    2^k * shortcut^[k] n = 3 ^ oddSteps k n * n + fineOffset k n := by
  induction k with
  | zero => simp [oddSteps, fineOffset]
  | succ k ih =>
    rw [fineOffset, oddSteps_succ, pow_add (3:ℕ), pow_succ (2:ℕ) k, mul_assoc,
      iterate_succ_apply', twice_shortcut, mul_add, mul_left_comm (2^k) _ (shortcut^[k] n), ih]
    ring

theorem fineOffset_bound (k n : ℕ) : fineOffset k n ≤ 6^k := by
  induction k with
  | zero => simp [fineOffset]
  | succ k ih =>
    have he : 2^k ≤ (6:ℕ)^k := Nat.pow_le_pow_left (by decide) k
    rw [fineOffset, pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[k] n) with h|h <;> rw [h] <;>
      norm_num <;> omega

theorem fine_same_word {k n m : ℕ}
    (hw : ∀ i < k, shortcut^[i] n % 2 = shortcut^[i] m % 2) :
    oddSteps k n = oddSteps k m ∧ fineOffset k n = fineOffset k m := by
  induction k with
  | zero => simp [oddSteps, fineOffset]
  | succ k ih =>
    obtain ⟨ho, hb⟩ := ih (fun i hi => hw i (by omega))
    simp only [oddSteps_succ, fineOffset, ho, hb, hw k (by omega), and_self]

/-- 清去仿射不动点的分母，不在自然数上作截断减法。 -/
def fineCentered (r n x : ℕ) : ℤ :=
  ((3:ℤ) ^ oddSteps r n - 2^r) * x + fineOffset r n

theorem fineCentered_initial (r n : ℕ) :
    fineCentered r n n = (2:ℤ)^r * ((shortcut^[r] n : ℤ) - n) := by
  have h : (2:ℤ)^r * shortcut^[r] n = (3:ℤ) ^ oddSteps r n * n + fineOffset r n := by
    exact_mod_cast fine_affine r n
  rw [fineCentered, mul_sub, h]
  ring

theorem fineCentered_step {r n x : ℕ}
    (hw : ∀ i < r, shortcut^[i] x % 2 = shortcut^[i] n % 2) :
    (2:ℤ)^r * fineCentered r n (shortcut^[r] x) =
      (3:ℤ) ^ oddSteps r n * fineCentered r n x := by
  have he := fine_affine r x
  obtain ⟨ho,hb⟩ := fine_same_word hw
  rw [ho,hb] at he
  have hz : (2:ℤ)^r * shortcut^[r] x = (3:ℤ) ^ oddSteps r n * x + fineOffset r n := by
    exact_mod_cast he
  unfold fineCentered
  rw [mul_add, mul_left_comm ((2:ℤ)^r) _ (↑(shortcut^[r] x)), hz]
  ring

end FormalDerivativeCollatz
