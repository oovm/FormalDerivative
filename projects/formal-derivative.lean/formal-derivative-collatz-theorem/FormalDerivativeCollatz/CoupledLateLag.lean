import FormalDerivativeCollatz.CoupledLateColumn

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- No irrationality estimate is required for this finite clock test. -/
theorem integer_log_gap {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    1 / ((u:ℝ)+1) ≤ |log u-log v| := by
  have h : 1 / ((u:ℝ)+1) ≤ log ((u:ℝ)+1)-log u := by
    have hc := (log_width hu (Nat.le_succ u)).1
    push_cast at hc
    simpa using hc
  rcases hne.lt_or_gt with hlt|hlt
  · have hc := log_le_log (by positivity : (0:ℝ) < (u:ℝ)+1)
      (by exact_mod_cast hlt : (u:ℝ)+1 ≤ v)
    linarith only [h,hc,neg_le_abs (log u-log v)]
  · have hc := (log_width hv hlt.le).1
    have hg : (1:ℝ) ≤ (u:ℝ)-v := by
      rw [le_sub_iff_add_le,add_comm]
      exact_mod_cast hlt
    have hh := one_div_le_one_div_of_le (by positivity : (0:ℝ) < u)
      (by linarith : (u:ℝ) ≤ (u:ℝ)+1)
    exact hh.trans ((div_le_div_of_nonneg_right hg (by positivity)).trans
      (hc.trans (le_abs_self _)))

theorem late_positive_lag {l m i j : ℕ} (hl : m < l) :
    1 / ((2:ℝ)^(l-m)+1) ≤ |((l:ℝ)-m)*log 2 - ((i:ℝ)-j)*log 3| := by
  have ht : (0:ℕ) < l-m := by omega
  have h2 : 0 < (2:ℕ)^(l-m) := by positivity
  have hne (n : ℕ) : (2:ℕ)^(l-m) ≠ 3^n := by
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [hb,pow_succ]
    have := Nat.odd_iff.mp (show Odd (3^n) from (by decide : Odd 3).pow)
    omega
  have h (n : ℕ) := integer_log_gap h2 (by positivity : 0 < (3:ℕ)^n) (hne n)
  by_cases hij : j ≤ i
  · have hh := h (i-j)
    push_cast at hh
    rw [log_pow,log_pow,Nat.cast_sub hl.le,Nat.cast_sub hij] at hh
    exact hh
  · have hh := h 0
    simp only [pow_zero,Nat.cast_one,log_one,sub_zero,Nat.cast_pow,Nat.cast_ofNat,log_pow,
      Nat.cast_sub hl.le] at hh
    have ha : 0 ≤ ((l:ℝ)-m)*log 2 :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hl.le)) (log_pos (by norm_num)).le
    have hb : ((i:ℝ)-j)*log 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast (lt_of_not_ge hij).le))
        (log_pos (by norm_num)).le
    rw [abs_of_nonneg ha] at hh
    exact hh.trans ((show ((l:ℝ)-m)*log 2 ≤ ((l:ℝ)-m)*log 2 - ((i:ℝ)-j)*log 3 by
      linarith only [hb]).trans (le_abs_self _))

theorem late_lag_gap {x y l m : ℕ} (hne : l ≠ m) :
    1 / ((2:ℝ)^(l-m+(m-l))+1) ≤ |clockForm x y l m| := by
  rcases hne.lt_or_gt with h|h
  · have he : clockForm x y l m = -clockForm y x m l := by unfold clockForm; ring
    rw [he,abs_neg,Nat.sub_eq_zero_of_le h.le,zero_add]
    exact late_positive_lag h
  · rw [Nat.sub_eq_zero_of_le h.le,add_zero]
    exact late_positive_lag h

end FormalDerivativeCollatz.Coupling
