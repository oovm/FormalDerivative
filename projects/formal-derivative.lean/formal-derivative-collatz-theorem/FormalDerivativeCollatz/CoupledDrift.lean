import FormalDerivativeCollatz.CoupledWeight

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

/-! A concave correction pays for the waiting time on entering a new level. -/

def cap (d : ℕ) := (199/200 : ℝ)^d
def curve (d : ℕ) := (d:ℝ) + 400000000 * (1 - cap d)
def delay (s : Gap) := 6 * scale s.1 * joint s.1 s.2
def potential (s : Gap) := curve s.1 + delay s + weight s

theorem cap_succ (d : ℕ) : cap (d+1) = cap d * (199/200) := pow_succ _ _

private theorem cap_budget (d : ℕ) : (d+1:ℝ)*scale d ≤ 198 * cap d := by
  suffices hh : ((d:ℝ)+198)*scale d ≤ 198 * cap d by
    linarith only [hh,scale_pos d]
  induction d with
  | zero => norm_num [cap,scale]
  | succ d ih =>
    rw [cap_succ,scale_succ,Nat.cast_succ]
    linarith only [ih,mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) (scale_pos d).le]

theorem weight_nonneg (s : Gap) : 0 ≤ weight s :=
  mul_nonneg (scale_pos _).le (size_nonneg _ _)

theorem potential_lower (s : Gap) : (s.1:ℝ) + weight s ≤ potential s := by
  have hc : cap s.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hj : 0 ≤ delay s := mul_nonneg (mul_nonneg (by norm_num) (scale_pos _).le)
    (Nat.cast_nonneg _)
  unfold potential curve
  linarith

theorem potential_zero : potential (0,0) = 0 := by
  norm_num [potential,curve,cap,delay,joint,weight,size,scale]

private theorem delay_bound (d : ℕ) (e : ℤ) :
    delay (d,e) ≤ 12 * d * scale d := by
  have h : (joint d e:ℝ) ≤ 2*d := by exact_mod_cast joint_le d e
  change 6 * scale d * joint d e ≤ _
  linarith only [mul_le_mul_of_nonneg_left h (scale_pos d).le]

private theorem delay_pair (d : ℕ) (e f : ℤ) :
    curve (d+2) + delay (d+2,e) + (curve d + delay (d,f)) + 4*scale (d+1) <
      2*curve (d+1) := by
  have h := delay_bound (d+2) e
  have h' := delay_bound d f
  simp only [curve,cap_succ,scale_succ,Nat.cast_add,Nat.cast_ofNat,Nat.cast_succ] at h ⊢
  linarith only [h,h',cap_budget d,scale_pos d,
    mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) (scale_pos d).le]

theorem potential_drift_pos (d : ℕ) (e : ℤ) (hd : 0 < d) :
    potential (left (d,e)) + potential (right (d,e)) < 2*potential (d,e) := by
  have hw := weight_drift (d,e)
  have hn := weight_nonneg (d,e)
  have hmain : curve (left (d,e)).1 + delay (left (d,e)) +
      (curve (right (d,e)).1 + delay (right (d,e))) + 4*scale d <
      2 * (curve d + delay (d,e)) := by
    by_cases he : e%2 = 0
    · have hj : (joint d (e/2) : ℝ) + joint d ((3*e+1-3^d)/2) + 1 ≤
          2 * (joint d e:ℝ) := by exact_mod_cast joint_delay hd he
      simp only [left,right,he,ite_true,delay]
      linarith only [mul_le_mul_of_nonneg_left hj (scale_pos d).le,scale_pos d]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      have hj : 0 ≤ delay (k+1,e) := mul_nonneg
        (mul_nonneg (by norm_num) (scale_pos _).le) (Nat.cast_nonneg _)
      simp only [left,right,he,ite_false]
      exact (delay_pair k _ _).trans_le (by linarith only [hj])
  change _ ≤ 49/25 * weight (d,e) + 4 * scale d at hw
  unfold potential
  change _ < 2*(curve d + delay (d,e) + weight (d,e))
  linarith only [hmain, hw, hn]

theorem potential_drift_zero (e : ℤ) (he : 300000000 < size 0 e) :
    potential (left (0,e)) + potential (right (0,e)) < 2*potential (0,e) := by
  have hw := weight_drift (0,e)
  have h0 : weight (0,e) = size 0 e := by simp [weight,scale]
  have aux (s : Gap) (hs : s.1 ≤ 1) : curve s.1 + delay s ≤ 2000013 := by
    obtain ⟨d,f⟩ := s
    change d ≤ 1 at hs
    have hh := delay_bound d f
    rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;>
      norm_num [curve,cap,scale] at hh ⊢ <;> linarith
  have hl := aux (left (0,e)) (by simp [left]; split <;> simp)
  have hr := aux (right (0,e)) (by simp [right]; split <;> simp)
  have h := potential_lower (0,e)
  change _ ≤ 49/25 * weight (0,e) + 4 * scale 0 at hw
  rw [show scale 0 = 1 by norm_num [scale]] at hw
  change ((0:ℕ):ℝ) + weight (0,e) ≤ _ at h
  norm_num only [Nat.cast_zero] at h
  unfold potential at h ⊢
  linarith only [hl,hr,hw,h,h0,he]

end

end FormalDerivativeCollatz.Coupling
