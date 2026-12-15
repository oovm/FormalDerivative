import FormalDerivativeCollatz.CoupledPackingScale

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

theorem grid_log_exclusion {x y l m R : ℕ} (hx : 0 < x) (hxy : x < y)
    (hl : GridWindow R x l) (hm : GridWindow R y m) (hd : l-m+(m-l) < R.sqrt)
    (ha : joinError (512*R) < log y-log x)
    (hb : log y-log x + joinError (512*R) < 1/((2:ℝ)^R.sqrt+1))
    (hc : log y-log x + joinError (512*R) < log 3)
    (he : shortcut^[l] x = shortcut^[m] y) : False := by
  have hy := hx.trans hxy
  by_cases h : l = m
  · subst m
    rcases meet_same_time_cost hx hxy he with ⟨_,h⟩|⟨_,h⟩
    · exact ha.not_ge (h.trans (hl.error hx))
    · linarith only [hc,h,hm.error hy]
  have ht := meet_clock_bound hx hy he (hl.error hx) (hm.error hy)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (log_le_log (by positivity) (by exact_mod_cast hxy.le : (x:ℝ) ≤ y)))] at ht
  exact hb.not_ge (((integer_clock_gap R.sqrt) x y l m h hd.le).trans ht)

theorem grid_distance_exclusion {x y l m R : ℕ} (hr : 1 ≤ R)
    (hx : 0 < x) (hxy : x < y)
    (hl : GridWindow R x l) (hm : GridWindow R y m) (hd : l-m+(m-l) < R.sqrt)
    (ha : y ≤ 2^(9*R)*(y-x)) (hb : 4*2^R.sqrt*(y-x) ≤ x)
    (he : shortcut^[l] x = shortcut^[m] y) : False := by
  have hy := hx.trans hxy
  have h₁ : (y:ℝ) ≤ 2^(9*R)*((y:ℝ)-x) := by
    rw [← Nat.cast_sub hxy.le]
    exact_mod_cast ha
  have h₂ : 4*(2:ℝ)^R.sqrt*((y:ℝ)-x) ≤ x := by
    rw [← Nat.cast_sub hxy.le]
    exact_mod_cast hb
  obtain ⟨h₃,h₄⟩ := log_width hx hxy.le
  have hu : log y-log x ≤ 1/(4*(2:ℝ)^R.sqrt) := by
    refine h₄.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact h₂
  have hj := grid_tail R hr
  have ht : joinError (512*R) ≤ 1/(4*(2:ℝ)^R.sqrt) := by
    refine hj.trans (one_div_le_one_div_of_le (by positivity) ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (by have := Nat.sqrt_le_self R; omega)) (by norm_num)
  have hs : (1:ℝ) < 2^R.sqrt := one_lt_pow₀ (by norm_num) (by omega)
  have hw := add_le_add hu ht
  rw [← add_div] at hw
  refine grid_log_exclusion hx hxy hl hm hd (hj.trans_lt (lt_of_lt_of_le ?_ h₃))
    (hw.trans_lt ?_) (hw.trans_lt ?_) he
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [h₁,show (0:ℝ) < y by positivity]
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hs]
  · have ht' := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3⁻¹)
    rw [log_inv] at ht'
    apply lt_trans _ (show (1:ℝ)/2 < log 3 by linarith only [ht'])
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hs]

theorem no_contact_of_gap {R L u v : ℕ} (hr : 1 ≤ R) (hu : 0 < u) (hv : u+1 < v)
    (ha : v+1 ≤ 2^(9*R)*(v-(u+1))) (hb : 4*2^R.sqrt*(v+1-u) ≤ u) :
    ¬ HighContact R L u v := by
  rintro ⟨x,y,l,m,hx,hy,_,_,hl,hm,hd,he⟩
  exact grid_distance_exclusion hr (by omega) (by omega) hl hm hd
    ((show y ≤ v+1 by omega).trans (ha.trans
      (Nat.mul_le_mul_left _ (by omega)))) ((Nat.mul_le_mul_left _ (by omega)).trans
      (hb.trans (by omega))) he

end FormalDerivativeCollatz.Coupling
