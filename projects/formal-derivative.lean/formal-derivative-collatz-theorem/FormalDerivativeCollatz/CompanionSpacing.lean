import FormalDerivativeCollatz.MinusCompanion

/-! Small real companion gaps force the same initial division word.
The integer orbit then pays for these matching digits by divisibility. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {a x : ℕ → ℕ} {c : ℕ → ℝ}

theorem MinusCompanion.one_le (hc : MinusCompanion a c)
    (ha : ∀ i, 0 < a i) (i : ℕ) : 1 ≤ c i := by
  have hl (k j : ℕ) : 1 - (2/3:ℝ)^k ≤ c j := by
    induction k generalizing j with
    | zero => simpa using hc.nonneg j
    | succ k ih =>
      have hb : (2:ℝ) ≤ 2^a j := by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (ha j)
      have hu := mul_le_mul_of_nonneg_right hb (hc.nonneg (j+1))
      rw [pow_succ]
      linarith only [hu,hc.step j,ih (j+1)]
  by_contra! h
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h) (by norm_num : (2:ℝ)/3 < 1)
  linarith [hl k i]

theorem companion_ordered_gap (hc : MinusCompanion a c) (ha : ∀ i, 0 < a i)
    {i j : ℕ} {C : ℝ} (hC : C < 2) (hi : c (i+1) ≤ C) (he : a i < a j) :
    (2/3:ℝ) * (2-C) ≤ c j - c i := by
  have ht : (2:ℝ) ≤ 2^a i := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (ha i)
  have hd : (2:ℝ)^a i * 2 ≤ 2^a j := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) he
  have hj := mul_le_mul_of_nonneg_left (hc.one_le ha (j+1)) (by positivity : (0:ℝ) ≤ 2^a j)
  have hh := mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ 2^a i)
  have hk := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hC.le)
  linarith only [hc.step i,hc.step j,hj,hd,hh,hk]

theorem MinusCompanion.close_prefix_dvd (hc : MinusCompanion a c)
    (h : ∀ i, 2^a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {i j r : ℕ} {C : ℝ} (hC : C < 2)
    (hi : ∀ k < r, c (i+k+1) ≤ C) (hj : ∀ k < r, c (j+k+1) ≤ C)
    (hd : |c i - c j| < (2/3:ℝ)^r * (2-C)) :
    2^(r+1) ∣ x j - x i := by
  have ha (t : ℕ) : 0 < a t := (shortcut_odd_run (ho t) (h t) (ho _)).1
  induction r generalizing i j with
  | zero =>
    have := Nat.odd_iff.mp (ho i)
    have := Nat.odd_iff.mp (ho j)
    rw [pow_one]; omega
  | succ r ih =>
    have hu := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) (by omega : 1 ≤ r+1))
      (sub_nonneg.mpr hC.le)
    rw [pow_one] at hu
    have hs := abs_lt.mp (hd.trans_le hu)
    have he : a i = a j := by
      rcases lt_trichotomy (a i) (a j) with hl|hl|hl
      · linarith [companion_ordered_gap hc ha hC (hi 0 (by omega)) hl]
      · exact hl
      · linarith [companion_ordered_gap hc ha hC (hj 0 (by omega)) hl]
    have hnext : |c (i+1) - c (j+1)| < (2/3:ℝ)^r * (2-C) := by
      have h1 := hc.step i
      have h2 := hc.step j
      rw [← he] at h2
      have eq : (2:ℝ)^a i * (c (i+1) - c (j+1)) = 3*(c i - c j) := by linarith
      have hab := congrArg abs eq
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^a i),
        abs_of_pos (by norm_num : (0:ℝ) < 3)] at hab
      have ht : (2:ℝ) ≤ 2^a i := by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (ha i)
      rw [pow_succ] at hd
      linarith only [hab,hd,mul_le_mul_of_nonneg_right ht (abs_nonneg (c (i+1) - c (j+1)))]
    have hdiv := ih (i := i+1) (j := j+1)
      (fun k hk => by rw [show i+1+k = i+(k+1) by omega]; exact hi _ (by omega))
      (fun k hk => by rw [show j+1+k = j+(k+1) by omega]; exact hj _ (by omega)) hnext
    apply ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left
    have hmul := Nat.mul_dvd_mul (pow_dvd_pow 2 (show 1 ≤ a i from ha i)) hdiv
    rw [← pow_add,add_comm 1,Nat.mul_sub,h i,he,h j] at hmul
    rw [Nat.mul_sub]
    simpa only [Nat.add_sub_add_right] using hmul

end FormalDerivativeCollatz
