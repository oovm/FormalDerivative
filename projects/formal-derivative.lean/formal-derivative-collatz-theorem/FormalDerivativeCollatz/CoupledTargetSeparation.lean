import FormalDerivativeCollatz.CoupledTargetBlock

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

theorem target_label_spacing {a c q r R d : ℕ} {w : ℝ}
    (h₁ : w ≤ a*log 2-q*log 3) (h₂ : a*log 2-q*log 3 ≤ w+2*log 2)
    (h₃ : w ≤ c*log 2-r*log 3) (h₄ : c*log 2-r*log 3 ≤ w+2*log 2)
    (hq : q+d+2 ≤ r) (hr : 2*r ≤ R) : a+d ≤ c ∧ c ≤ a+R+2 := by
  have hp : (0:ℝ) < log 2 := log_pos (by norm_num)
  have ha : log 2 ≤ log 3 := log_le_log (by norm_num) (by norm_num)
  have hb : log 3 ≤ 2*log 2 := by
    rw [← show log ((2:ℝ)^2) = 2*log 2 by rw [log_pow]; norm_num]
    exact log_le_log (by norm_num) (by norm_num)
  have hx : ((q:ℝ)+d+2)*log 3 ≤ r*log 3 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (hp.le.trans ha)
  have hy : 2*(r:ℝ)*log 2 ≤ R*log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hp.le
  have h : (a:ℝ)+d ≤ c ∧ (c:ℝ) ≤ a+R+2 := by
    constructor
    · apply le_of_mul_le_mul_right _ hp
      linarith only [hx,h₂,h₃,mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ d+2 by positivity)]
    · apply le_of_mul_le_mul_right _ hp
      linarith only [hy,h₁,h₄,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg r),
        mul_nonneg (Nat.cast_nonneg q) (hp.le.trans ha)]
  exact_mod_cast h

variable {R n d i j u v l m x y : ℕ} {w : ℝ}

theorem TargetCut.colors (h : TargetCut n R d i u w) : ¬ HitsOne u ∧ HitsOne (u+1) := by
  obtain ⟨_,_,_,_,_,_,_,hc⟩ := h
  exact ⟨hc.miss,hc.hit⟩

theorem TargetCut.excludes (h : TargetCut n R d i u w) (h' : TargetCut n R d j v w)
    (hr : 1 ≤ R) (hn : 32^(512*R) ≤ n) (hd : d ≤ R) (hij : i < j)
    (hx : x = u ∨ x = u+1) (hy : y = v ∨ y = v+1)
    (hl : GridWindow R x l) (hm : GridWindow R y m) (ht : l-m+(m-l) < d)
    (he : shortcut^[l] x = shortcut^[m] y) : False := by
  obtain ⟨q,a,_,ha,_,h₁,h₂,hu⟩ := h
  obtain ⟨r,c,hb,_,hr',h₃,h₄,hv⟩ := h'
  have hs := Nat.mul_le_mul_left (4*d) hij
  rw [Nat.mul_succ] at hs
  have hg := target_label_spacing h₁ h₂ h₃ h₄ (by omega : q+d+2 ≤ r) hr'
  have hp := lt_of_lt_of_le (by positivity) hn
  obtain ⟨hx',hu'⟩ := hu.tag hp hx
  obtain ⟨hy',hv'⟩ := hv.tag hp hy
  obtain ⟨h₅,h₆⟩ := grid_budget hr hn
  have hf := label_meeting_of_error hx' hy' he hu' hv' (hl.error hx') (hm.error hy')
    (formGap_integer (9*R)) h₅ h₆ (by omega)
  omega

theorem TargetCut.same (h : TargetCut n R d i u w)
    (hr : 1 ≤ R) (hn : 32^(512*R) ≤ n) (hd : d ≤ R)
    (hx : x = u ∨ x = u+1) (hy : y = u ∨ y = u+1)
    (hl : GridWindow R x l) (hm : GridWindow R y m) (ht : l-m+(m-l) < d)
    (he : shortcut^[l] x = shortcut^[m] y) : x = y ∧ l = m := by
  obtain ⟨q,a,_,_,_,_,_,hc⟩ := h
  have hp := lt_of_lt_of_le (by positivity) hn
  obtain ⟨hx',hu'⟩ := hc.tag hp hx
  obtain ⟨hy',hv'⟩ := hc.tag hp hy
  obtain ⟨h₅,h₆⟩ := grid_budget hr hn
  have hf := label_meeting_of_error hx' hy' he hu' hv' (hl.error hx') (hm.error hy')
    (formGap_integer (9*R)) h₅ h₆ (by omega)
  have hi : HitsOne x ↔ HitsOne y := by rw [hits_shortcut x l,hits_shortcut y m,he]
  refine ⟨?_,by omega⟩
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rfl
  · exact (hc.miss (hi.mpr hc.hit)).elim
  · exact (hc.miss (hi.mp hc.hit)).elim
  · rfl

end FormalDerivativeCollatz.Coupling
