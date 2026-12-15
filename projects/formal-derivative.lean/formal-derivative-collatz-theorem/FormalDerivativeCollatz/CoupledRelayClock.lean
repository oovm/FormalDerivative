import FormalDerivativeCollatz.CoupledLateRows
import FormalDerivativeCollatz.OrderedRelay

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real
noncomputable section

/-- Clock labels a,b record a lift by 2^a / 3^b about a common center. -/
def labelError (x a b : ℕ) (z : ℝ) : ℝ :=
  log x - (z + a*log 2 - b*log 3)

def formGap (J : ℕ) (g : ℝ) : Prop :=
  ∀ l m i j : ℕ, l ≠ m → l-m+(m-l) ≤ J →
    g ≤ |((l:ℝ)-m)*log 2 - ((i:ℝ)-j)*log 3|

theorem formGap_integer (J : ℕ) : formGap J (1/((2:ℝ)^J+1)) := by
  intro l m i j hne hd
  refine (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd) _)).trans ?_
  rcases hne.lt_or_gt with h|h
  · rw [Nat.sub_eq_zero_of_le h.le,zero_add]
    rw [show ((l:ℝ)-m)*log 2 - ((i:ℝ)-j)*log 3 =
      -(((m:ℝ)-l)*log 2 - ((j:ℝ)-i)*log 3) by ring,abs_neg]
    exact late_positive_lag h
  · rw [Nat.sub_eq_zero_of_le h.le,add_zero]
    exact late_positive_lag h

theorem label_meeting_bound {x y l m : ℕ} (a b c d : ℕ) (z : ℝ)
    {r E : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : shortcut^[l] x = shortcut^[m] y)
    (ha : |labelError x a b z| ≤ r) (hb : |labelError y c d z| ≤ r)
    (hl : pathError x l ≤ E) (hm : pathError y m ≤ E) :
    |(((l+c:ℕ):ℝ)-(m+a:ℕ))*log 2 -
      (((oddSteps l x+d:ℕ):ℝ)-(oddSteps m y+b:ℕ))*log 3| ≤ 2*r+E := by
  have h := meet_error_balance he
  have hu := (pathError_between hx l).1
  have hv := (pathError_between hy m).1
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  unfold labelError at ha₁ ha₂ hb₁ hb₂
  unfold clockForm at h
  push_cast
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem label_meeting_of_error {x y l m a b c d p J : ℕ} {z r g : ℝ}
    (hx : 0 < x) (hy : 0 < y) (he : shortcut^[l] x = shortcut^[m] y)
    (ha : |labelError x a b z| ≤ r) (hb : |labelError y c d z| ≤ r)
    (hl : pathError x l ≤ joinError p) (hm : pathError y m ≤ joinError p)
    (hg : formGap J g) (hc : 2*r+joinError p < g) (h3 : 2*r+joinError p < log 3)
    (hd : (l+c)-(m+a)+((m+a)-(l+c)) ≤ J) :
    l+c = m+a ∧ oddSteps l x+d = oddSteps m y+b := by
  have h := label_meeting_bound a b c d z hx hy he ha hb hl hm
  have ht : l+c = m+a := by
    by_contra hn
    exact hc.not_ge ((hg _ _ _ _ hn hd).trans h)
  rw [ht,sub_self,zero_mul,zero_sub,abs_neg,abs_mul,abs_of_pos
    (log_pos (by norm_num : (1:ℝ) < 3))] at h
  refine ⟨ht,?_⟩
  by_contra hn
  have hu (i j : ℕ) (hne : i ≠ j) : (1:ℝ) ≤ |(i:ℝ)-j| := by
    rcases hne.lt_or_gt with he|he
    · rw [abs_sub_comm]
      apply le_trans _ (le_abs_self _)
      rw [le_sub_iff_add_le,add_comm]
      exact_mod_cast he
    · apply le_trans _ (le_abs_self _)
      rw [le_sub_iff_add_le,add_comm]
      exact_mod_cast he
  exact h3.not_ge ((le_mul_of_one_le_left (log_pos (by norm_num : (1:ℝ) < 3)).le
    (hu _ _ hn)).trans h)

theorem label_meeting_unique {x y l m a b c d p J : ℕ} {z r g : ℝ}
    (hx : 0 < x) (hy : 0 < y) (he : shortcut^[l] x = shortcut^[m] y)
    (ha : |labelError x a b z| ≤ r) (hb : |labelError y c d z| ≤ r)
    (hl : AboveUntil x (32^p) l) (hm : AboveUntil y (32^p) m)
    (hi : Set.InjOn (fun u => shortcut^[u] x) (Set.Iio l))
    (hj : Set.InjOn (fun u => shortcut^[u] y) (Set.Iio m))
    (hg : formGap J g) (hc : 2*r+joinError p < g) (h3 : 2*r+joinError p < log 3)
    (hd : (l+c)-(m+a)+((m+a)-(l+c)) ≤ J) :
    l+c = m+a ∧ oddSteps l x+d = oddSteps m y+b :=
  label_meeting_of_error hx hy he ha hb (pathError_tail hx hi hl) (pathError_tail hy hj hm)
    hg hc h3 hd

end

end FormalDerivativeCollatz.Coupling
