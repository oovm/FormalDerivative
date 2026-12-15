import FormalDerivativeCollatz.CoupledLagWitness
import FormalDerivativeCollatz.CoupledMixedSuffix
import FormalDerivativeCollatz.CoupledBinaryWords

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 低位由 A/d 给出，但不是实数意义下的原值。保留实际二进整除，
不必假设 d 为奇数，也不在模环内除以 d。 -/
def LowAnchor (x l : ℕ) (d A : ℤ) : Prop :=
  d ≠ 0 ∧ d * (x:ℤ) ≠ A ∧ (2:ℤ)^l ∣ d * (x:ℤ) - A

theorem lowAnchor_prefix {x l b : ℕ} {d A : ℤ} (ha : LowAnchor x l d A)
    (hb : b ≤ l) : LowAnchor x b d A :=
  ⟨ha.1,ha.2.1,dvd_trans (pow_dvd_pow (2:ℤ) hb) ha.2.2⟩

/-- 用实际分支传递参照值，右端分子由左端整除决定，且差异不会消失。 -/
theorem lowAnchor_witness {x l : ℕ} {d A : ℤ} (ha : LowAnchor x l d A) :
    ∃ B : ℤ, LagWitness x l d A B := by
  obtain ⟨hd,hn,z,hz⟩ := ha
  have hf : (2:ℤ)^l * (shortcut^[l] x : ℤ) =
      3^oddSteps l x * (x:ℤ) + fineOffset l x := by exact_mod_cast fine_affine l x
  refine ⟨d * (shortcut^[l] x : ℤ) - 3^oddSteps l x * z,hd,?_,?_⟩
  · linear_combination -d * hf - (3:ℤ)^oddSteps l x * hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h,mul_zero] at hz
    exact hn (sub_eq_zero.mp hz)
  have hp := mul_ne_zero (show (3:ℤ)^oddSteps l x ≠ 0 by positivity) hz0
  intro he
  exact hp (by linarith only [he])

/-- 另一正整数不必位于当前轨道上。同词使两份加一项完全相消。 -/
theorem lowAnchor_of_copy {x y l : ℕ} (hne : x ≠ y)
    (hw : ∀ i < l, shortcut^[i] x % 2 = shortcut^[i] y % 2) :
    LowAnchor x l 1 (y:ℤ) := by
  have hm : Nat.ModEq (2^l) y x := (parity_word_mod hw).symm
  refine ⟨one_ne_zero,by simpa using hne,?_⟩
  rw [one_mul]
  simpa using (Nat.modEq_iff_dvd.mp hm)

/-- 两端分子不必相等。高度只付给被复制的分支一次，允许有符号的参照。 -/
theorem lagWitness_end_bound {x l : ℕ} {d A B : ℤ} (hw : LagWitness x l d A B) :
    (2:ℤ)^l * |B| ≤ 3^l * (|A| + |d|) := by
  have ho : (3:ℤ)^oddSteps l x ≤ 3^l := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) (prefix_odds_le l x)
  have hf : (fineOffset l x : ℤ) ≤ 3^l := by
    have hnat : fineOffset l x ≤ (3:ℕ)^l :=
      (Nat.le_add_right _ _).trans (offset_below_odd x l)
    exact_mod_cast hnat
  have he : (2:ℤ)^l * B = 3^oddSteps l x * A + (fineOffset l x : ℤ) * d := by
    linear_combination -hw.2.1
  calc
    (2:ℤ)^l * |B| = |(2:ℤ)^l * B| := by rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^l)]
    _ ≤ |(3:ℤ)^oddSteps l x * A| + |(fineOffset l x : ℤ) * d| := by
      rw [he]; exact abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 3^oddSteps l x),
        abs_of_nonneg (by positivity : (0:ℤ) ≤ (fineOffset l x : ℤ)),mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right ho (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hf (abs_nonneg _))

end FormalDerivativeCollatz.Coupling
