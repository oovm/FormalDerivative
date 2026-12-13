import FormalDerivativeRiemann.DedekindPrimeReturn

/-! A uniform two-sided comparison of adjacent complex powers. The real-part factor removes the singularity at the vertical diameter. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem edge_complex_step {z : ℂ} (hz : ‖z‖ < 1) {x : ℝ} (hx : 1 ≤ x) :
    ‖(x:ℂ)^(-z-1) - ((x+1:ℝ):ℂ)^(-z-1)‖ ≤ 2 * x^(-z.re-1-1) := by
  let w := -z-1
  have hp := zero_lt_one.trans_le hx
  have hr := (abs_lt.mp ((abs_re_le_norm z).trans_lt hz)).1
  have hw : w ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [w,sub_re,neg_re,one_re,zero_re] at he
    linarith
  have hder (t : ℝ) (ht : t ∈ Set.Icc x (x+1)) :
      HasDerivWithinAt (fun v : ℝ => (v:ℂ)^w) (w * (t:ℂ)^(w-1)) (Set.Icc x (x+1)) t :=
    (hasDerivAt_ofReal_cpow_const (hp.trans_le ht.1).ne' hw).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Set.Icc x (x+1)) :
      ‖w * (t:ℂ)^(w-1)‖ ≤ 2 * x^(-z.re-1-1) := by
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (hp.trans_le ht.1)]
    have hu : ‖w‖ ≤ 2 := (norm_sub_le (-z) 1).trans (by rw [norm_neg,norm_one]; linarith)
    refine mul_le_mul hu ?_ (Real.rpow_nonneg (hp.trans_le ht.1).le _) (by norm_num)
    simp only [w,sub_re,neg_re,one_re]
    exact Real.rpow_le_rpow_of_nonpos hp ht.1 (by linarith)
  have h := (convex_Icc x (x+1)).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  rw [add_sub_cancel_left,norm_one,mul_one,norm_sub_rev] at h
  exact h

theorem edge_real_step {a x : ℝ} (ha : |a| < 1) (hx : 1 ≤ x) :
    |a| * x^(a-1) ≤ 4 * |(x+1)^a - x^a| := by
  have hp := zero_lt_one.trans_le hx
  have hder (t : ℝ) (ht : x ≤ t) : HasDerivAt (fun u : ℝ => u^a) (a * t^(a-1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl (hp.trans_le ht).ne')
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => u^a)
    (fun u => a*u^(a-1)) (show x < x+1 by linarith)
    (fun u hu => (hder u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => hder u hu.1.le)
  rw [add_sub_cancel_left,div_one] at he
  have htp := hp.trans ht.1
  have h := Real.rpow_le_rpow_of_nonpos htp (show t ≤ 2*x by linarith [ht.2])
    (show a-1 ≤ 0 by linarith [(abs_lt.mp ha).2])
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le] at h
  have hlow : (1:ℝ)/4 ≤ 2^(a-1) := by
    have hl := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show -(2:ℝ) ≤ a-1 by linarith [(abs_lt.mp ha).1])
    norm_num [Real.rpow_neg] at hl
    exact hl
  have hstep := (mul_le_mul_of_nonneg_right hlow (Real.rpow_nonneg hp.le (a-1))).trans h
  rw [← he,abs_mul,abs_of_nonneg (Real.rpow_nonneg htp.le _)]
  linarith only [mul_le_mul_of_nonneg_left hstep (abs_nonneg a)]

theorem edge_adjacent {z : ℂ} (hz : ‖z‖ < 1) {n : ℕ} (hn : 0 < n) :
    |z.re| * (n:ℝ) * ‖(n:ℂ)^(-z-1) - ((n+1:ℕ):ℂ)^(-z-1)‖ ≤
      8 * |((n+1:ℕ):ℝ)^(-z.re) - (n:ℝ)^(-z.re)| := by
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := edge_real_step (a := -z.re) (by rw [abs_neg]; exact (abs_re_le_norm z).trans_lt hz) hx
  rw [abs_neg] at h
  have hh := edge_complex_step hz hx
  simp only [ofReal_add,ofReal_natCast,ofReal_one] at hh
  simp only [Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ |z.re| * (n:ℝ))).trans ?_
  rw [Real.rpow_sub_one (by positivity : (n:ℝ) ≠ 0) (-z.re-1)]
  have hp : (n:ℝ) ≠ 0 := by positivity
  calc
    _ = 2 * (|z.re| * (n:ℝ)^(-z.re-1)) := by field_simp
    _ ≤ _ := by linarith only [h]

end FormalDerivativeRiemann.Dedekind
