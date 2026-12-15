import FormalDerivativeCollatz.CoupledLateError

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real
noncomputable section

def clockForm (x y l m : ℕ) : ℝ :=
  ((l:ℝ)-m)*log 2 - ((oddSteps l x:ℝ)-oddSteps m y)*log 3

theorem meet_error_balance {x y l m : ℕ} (he : shortcut^[l] x = shortcut^[m] y) :
    clockForm x y l m = log x-log y + pathError x l-pathError y m := by
  unfold pathError clockForm
  rw [he]
  ring

theorem meet_clock_bound {x y l m : ℕ} {E : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : shortcut^[l] x = shortcut^[m] y)
    (ha : pathError x l ≤ E) (hb : pathError y m ≤ E) :
    |clockForm x y l m| ≤ |log x-log y|+E := by
  rw [meet_error_balance he]
  have hu := (pathError_between hx l).1
  have hv := (pathError_between hy m).1
  obtain ⟨hl,hr⟩ := abs_le.mp (le_refl |log x-log y|)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem log_width {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    ((y:ℝ)-x)/y ≤ log y-log x ∧ log y-log x ≤ ((y:ℝ)-x)/x := by
  have hy : 0 < y := hx.trans_le hxy
  have hl := log_le_sub_one_of_pos (by positivity : (0:ℝ) < (x:ℝ)/y)
  have hr := log_le_sub_one_of_pos (by positivity : (0:ℝ) < (y:ℝ)/x)
  rw [log_div (by positivity) (by positivity)] at hl hr
  rw [sub_div,sub_div,div_self (by positivity : (y:ℝ) ≠ 0),div_self (by positivity : (x:ℝ) ≠ 0)]
  constructor <;> linarith

theorem meet_same_time_cost {x y l : ℕ} (hx : 0 < x) (hxy : x < y)
    (he : shortcut^[l] x = shortcut^[l] y) :
    (oddSteps l x ≤ oddSteps l y ∧ log y-log x ≤ pathError x l) ∨
    (oddSteps l y < oddSteps l x ∧ log 3-(log y-log x) ≤ pathError y l) := by
  have h := meet_error_balance he
  simp only [clockForm,sub_self,zero_mul,zero_sub] at h
  have hp : 0 < log 3 := log_pos (by norm_num)
  rcases le_or_gt (oddSteps l x) (oddSteps l y) with ha|ha
  · have hd := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (show (oddSteps l x:ℝ) ≤ oddSteps l y by exact_mod_cast ha)) hp.le
    exact Or.inl ⟨ha,by linarith only [h,hd,(pathError_between (hx.trans hxy) l).1]⟩
  · have ha' : 1 ≤ (oddSteps l x:ℝ)-oddSteps l y := by
      rw [le_sub_iff_add_le,add_comm]
      exact_mod_cast ha
    have hd := mul_le_mul_of_nonneg_right ha' hp.le
    exact Or.inr ⟨ha,by linarith only [h,hd,(pathError_between hx l).1]⟩

theorem meet_same_time_floor {x y l H : ℕ} (hx : 0 < x) (hxy : x < y)
    (hclose : y ≤ 2*x) (hh : 0 < H) (he : shortcut^[l] x = shortcut^[l] y)
    (ha : ∀ j < l, H ≤ shortcut^[j] x) (hb : ∀ j < l, H ≤ shortcut^[j] y) :
    H*(y-x) ≤ l*y := by
  have hy := hx.trans hxy
  have hs := log_width hx hxy.le
  have hq : ((y:ℝ)-x)/y/3 ≤ (l:ℝ)/(3*H) := by
    rcases meet_same_time_cost hx hxy he with ⟨_,hc⟩|⟨_,hc⟩
    · have ht := pathError_high hh hx ha
      have hpos : 0 ≤ ((y:ℝ)-x)/y :=
        div_nonneg (sub_nonneg.mpr (by exact_mod_cast hxy.le)) (by positivity)
      linarith
    · have ht := pathError_high hh hy hb
      have hu := log_le_log (show (0:ℝ) < y by positivity)
        (show (y:ℝ) ≤ 2*x by exact_mod_cast hclose)
      rw [log_mul (by positivity) (by positivity)] at hu
      have hlog := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/3)
      rw [log_div (by norm_num) (by norm_num)] at hlog
      have hl : ((y:ℝ)-x)/y ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) x]
      linarith
  have hf : (H:ℝ) * ((y:ℝ)-x) ≤ (l:ℝ)*y := by
    field_simp at hq
    linarith
  rw [← Nat.cast_sub hxy.le] at hf
  exact_mod_cast hf

end

end FormalDerivativeCollatz.Coupling
