import FormalDerivativeSzpiro.TangentOverhead

/-! Balance costs arbitrarily little extra logarithmic slope above the
unavoidable base loss. No distribution of primes is assumed. -/
namespace FormalDerivative.Szpiro.FreyPowers

theorem restored_pow_dvd {n : ℕ} (hn : 0 < n) (k : ℕ) :
    restored n ^ k ∣ k.factorial ^ k * value n := by
  have hj := restored_pos n
  have hv := value_pos hn
  have hk := Nat.factorial_pos k
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  rw [Nat.factorization_mul (by positivity) hv.ne', Finsupp.add_apply,
    Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul,restored_order]
  split
  · rename_i h
    obtain ⟨hp,hd,hne⟩ := Nat.mem_primeFactors.mp h.1
    have he := (hp.dvd_iff_one_le_factorization hne).mp hd
    rcases le_total k p with hkp|hpk
    · have := Nat.le_of_dvd he h.2
      omega
    · have h1 := (hp.dvd_iff_one_le_factorization hk.ne').mp
        (Nat.dvd_factorial hp.pos hpk)
      exact (Nat.mul_le_mul_left k h1).trans (Nat.le_add_right _ _)
  · simp

theorem restored_log {d : ℝ} (hd : 0 < d) :
    ∃ B : ℝ, ∀ n : ℕ, 0 < n → Real.log (restored n) ≤ d * Real.log (value n) + B := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/d)
  have hk1 : 1 < (k:ℝ)*d := (div_lt_iff₀ hd).mp hk
  have hk0 := lt_trans (by positivity : (0:ℝ) < 1/d) hk
  refine ⟨Real.log k.factorial,?_⟩
  intro n hn
  have hj := restored_pos n
  have hv := value_pos hn
  have hf := Nat.factorial_pos k
  have hs := Nat.le_of_dvd (by positivity) (restored_pow_dvd hn k)
  have h : Real.log ((restored n : ℝ)^k) ≤
      Real.log ((k.factorial : ℝ)^k * value n) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hs)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
  have hx := Real.log_nonneg (by exact_mod_cast (hv : 1 ≤ value n) : (1:ℝ) ≤ value n)
  apply le_of_mul_le_mul_left _ hk0
  linarith [mul_le_mul_of_nonneg_right hk1.le hx]

theorem five_log {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 0 < n) :
    Real.log ((value n).factorization 5) ≤
      d * Real.log (value n) - Real.log (d * Real.log 5) - 1 := by
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have he := five_order_pos hn
  have h := Nat.le_of_dvd (value_pos hn) (Nat.ordProj_dvd (value n) 5)
  have hx : Real.log ((5:ℝ)^((value n).factorization 5)) ≤ Real.log (value n) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  rw [Real.log_pow] at hx
  have hu := Real.log_le_sub_one_of_pos
    (show 0 < (d*Real.log 5)*((value n).factorization 5 : ℝ) by positivity)
  rw [Real.log_mul (by positivity) (by positivity)] at hu
  linarith [mul_le_mul_of_nonneg_left hx hd.le]

theorem price_log {d : ℝ} (hd : 0 < d) :
    ∃ B : ℝ, ∀ n : ℕ, 0 < n →
      Real.log (price n) ≤ Real.log (baseLoss n) + d * Real.log (value n) + B := by
  have hd' := half_pos hd
  obtain ⟨B,hB⟩ := restored_log hd'
  refine ⟨B - Real.log (d/2 * Real.log 5) - 1,?_⟩
  intro n hn
  have hp := price_pos hn
  have hw := baseLoss_pos n
  have hj := restored_pos n
  have hf := five_order_pos hn
  have hs := Nat.le_of_dvd (by positivity) (price_upper hn)
  have hx : Real.log (price n) ≤
      Real.log ((baseLoss n : ℝ) * restored n * (value n).factorization 5) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hs)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity)] at hx
  linarith [hB n hn, five_log hd' hn]

/-- The derivative can depend on n. Only its reading at six is bounded. -/
def SmallReadings : Prop :=
  ∀ d : ℝ, 0 < d → ∃ B : ℝ, ∀ n : ℕ, 0 < n →
    ∃ D : ℕ → ℤ, Leibniz D ∧ D (value n) = D (6^n) ∧ D 6 ≠ 0 ∧
      6 * Real.log (D 6).natAbs ≤ (1+d) * Real.log (value n) + B

theorem smallReadings_iff_sixthThreshold : SmallReadings ↔ SixthThreshold := by
  constructor
  · intro h d hd
    obtain ⟨B,hB⟩ := h d hd
    refine ⟨B,?_⟩
    intro n hn
    obtain ⟨D,hD,hb,h₀,hs⟩ := hB n hn
    have hw := Nat.le_of_dvd (Int.natAbs_pos.mpr h₀) (hD.baseLoss_dvd hn hb)
    have hlog : Real.log (baseLoss n) ≤ Real.log (D 6).natAbs :=
      Real.log_le_log (by exact_mod_cast baseLoss_pos n) (by exact_mod_cast hw)
    linarith
  · intro h d hd
    obtain ⟨B,hB⟩ := h (d/2) (half_pos hd)
    obtain ⟨C,hC⟩ := price_log (show 0 < d/12 by positivity)
    refine ⟨B+6*C,?_⟩
    intro n hn
    obtain ⟨D,hD,h6,hb⟩ := price_attained hn
    refine ⟨D,hD,hb,by rw [h6]; exact Int.natCast_ne_zero.mpr (price_pos hn).ne',?_⟩
    rw [h6,Int.natAbs_natCast]
    linarith [hB n hn,hC n hn]

theorem quintic_iff_smallReadings :
    (∀ L : ℝ, 6 < L → QuinticBound L) ↔ SmallReadings :=
  quintic_iff_sixthThreshold.trans smallReadings_iff_sixthThreshold.symm

end FormalDerivative.Szpiro.FreyPowers
