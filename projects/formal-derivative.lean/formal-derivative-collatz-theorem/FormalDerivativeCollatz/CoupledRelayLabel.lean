import FormalDerivativeCollatz.CoupledRelayCut

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real
noncomputable section

theorem relay_label_bound {a q n x : ℕ} (hn : 0 < n)
    (hl : 2^a*n < 3^q*x) (hu : 3^q*x ≤ 2^a*(n+2)) :
    |labelError x a q (log n)| ≤ 2/(n:ℝ) := by
  have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  have h₁ := log_le_log (by positivity : (0:ℝ) < 2^a*n)
    (by exact_mod_cast hl.le : (2:ℝ)^a*n ≤ 3^q*x)
  have h₂ := log_le_log (by positivity : (0:ℝ) < 3^q*x)
    (by exact_mod_cast hu : (3:ℝ)^q*x ≤ 2^a*((n+2:ℕ):ℝ))
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at h₁ h₂
  have h₃ := (log_width hn (Nat.le_add_right n 2)).2
  rw [Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_left] at h₃
  rw [Nat.cast_add,Nat.cast_ofNat] at h₂
  unfold labelError
  rw [abs_of_nonneg (by linarith only [h₁])]
  linarith only [h₂,h₃]

structure PhaseCut (n q a u : ℕ) : Prop where
  lower : 2^a*n < 3^q*u
  upper : 3^q*(u+1) ≤ 2^a*(n+2)
  miss : ¬ HitsOne u
  hit : HitsOne (u+1)

theorem PhaseCut.tag {n q a u x : ℕ} (hc : PhaseCut n q a u)
    (hn : 0 < n) (hx : x = u ∨ x = u+1) :
    0 < x ∧ |labelError x a q (log n)| ≤ 2/(n:ℝ) := by
  have hl := hc.lower.trans_le (Nat.mul_le_mul_left (3^q) (show u ≤ x by omega))
  have hu := (Nat.mul_le_mul_left (3^q) (show x ≤ u+1 by omega)).trans hc.upper
  exact ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hl),relay_label_bound hn hl hu⟩

theorem phase_cut_sync {n q a u r c v x y t p J : ℕ} {g : ℝ}
    (hn : 0 < n) (hx : PhaseCut n q a u) (hy : PhaseCut n r c v)
    (hxu : x = u ∨ x = u+1) (hyv : y = v ∨ y = v+1)
    (he : shortcut^[t] x = shortcut^[t] y)
    (hl : AboveUntil x (32^p) t) (hm : AboveUntil y (32^p) t)
    (hi : Set.InjOn (fun w => shortcut^[w] x) (Set.Iio t))
    (hj : Set.InjOn (fun w => shortcut^[w] y) (Set.Iio t))
    (hg : formGap J g) (hc : 2*(2/(n:ℝ))+joinError p < g)
    (h3 : 2*(2/(n:ℝ))+joinError p < log 3)
    (hd : c-a+(a-c) ≤ J) : a = c := by
  obtain ⟨h₁,h₂⟩ := hx.tag hn hxu
  obtain ⟨h₃,h₄⟩ := hy.tag hn hyv
  have h := label_meeting_unique h₁ h₃ he h₂ h₄ hl hm hi hj hg hc h3 (by omega)
  omega

end

end FormalDerivativeCollatz.Coupling
