import FormalDerivativeCollatz.CompanionSpacing

/-! The gap test applies to a real companion even when only its
finite prefixes, and not its infinite word, have odd integer inputs. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {a : ℕ → ℕ} {c : ℕ → ℝ} {C : ℝ}

theorem MinusCompanion.shift_disagreement (hc : MinusCompanion a c) (ha : ∀ i, 0 < a i)
    (hC : C < 2) (hb : ∀ k, c k ≤ C) {i j t : ℕ} (hd : a (i+t) ≠ a (j+t)) :
    (2/3:ℝ)^(t+1)*(2-C) ≤ |c i-c j| := by
  induction t generalizing i j with
  | zero =>
    rw [pow_one]
    rcases lt_or_gt_of_ne hd with h|h
    · exact (companion_ordered_gap hc ha hC (hb _) h).trans (by simpa [abs_sub_comm] using
        (le_abs_self (c (j+0) - c (i+0))))
    · exact (companion_ordered_gap hc ha hC (hb _) h).trans (le_abs_self _)
  | succ t ih =>
    by_cases he : a i = a j
    · have ht := ih (i := i+1) (j := j+1) (by
        rw [show i+1+t = i+t.succ by omega,show j+1+t = j+t.succ by omega]; exact hd)
      have h2 := hc.step j
      rw [← he] at h2
      have eq : (2:ℝ)^a i * (c (i+1)-c (j+1)) = 3*(c i-c j) := by linarith [hc.step i]
      have hab := congrArg abs eq
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^a i),
        abs_of_pos (by norm_num : (0:ℝ) < 3)] at hab
      have hle : (2:ℝ) ≤ 2^a i := by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (ha i)
      rw [pow_succ _ (t.succ), Nat.succ_eq_add_one t]
      linarith only [ht,hab,mul_le_mul_of_nonneg_right hle (abs_nonneg (c (i+1)-c (j+1)))]
    · have he' : (2/3:ℝ)*(2-C) ≤ |c i-c j| := by
        rcases lt_or_gt_of_ne he with h|h
        · rw [abs_sub_comm]
          exact (companion_ordered_gap hc ha hC (hb _) h).trans (le_abs_self _)
        · exact (companion_ordered_gap hc ha hC (hb _) h).trans (le_abs_self _)
      have ht := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
        (show 1 ≤ t.succ+1 by omega)
      rw [pow_one] at ht
      exact (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hC.le)).trans he'

theorem MinusCompanion.fourfold_gap (hc : MinusCompanion a c) (ha : ∀ i, 0 < a i)
    (hb : ∀ k, c k ≤ 7/4) {i r : ℕ} (hr : 3 ≤ r)
    (hm : ∃ t < 4*r, a (i+t) ≠ a (i+r+t)) :
    1 ≤ (3^r:ℝ)^2 * |c i - c (i+r)| := by
  obtain ⟨t,ht,hd⟩ := hm
  have hg := hc.shift_disagreement ha (by norm_num : (7:ℝ)/4 < 2) hb hd
  have hl := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
    (show t+1 ≤ 4*r by omega)
  have hx : (2/3:ℝ)^(4*r) * (2-7/4) ≤ |c i-c (i+r)| :=
    (mul_le_mul_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 2-7/4)).trans hg
  have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16/9) hr
  calc
    _ ≤ (16/9:ℝ)^r * (2-7/4) := by norm_num at hu; linarith
    _ = (3^r:ℝ)^2 * ((2/3:ℝ)^(4*r)*(2-7/4)) := by
      rw [pow_mul (2/3:ℝ) 4,← pow_mul (3:ℝ),mul_comm r 2,pow_mul (3:ℝ),← mul_assoc (((3:ℝ)^2)^r),← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

end FormalDerivativeCollatz
