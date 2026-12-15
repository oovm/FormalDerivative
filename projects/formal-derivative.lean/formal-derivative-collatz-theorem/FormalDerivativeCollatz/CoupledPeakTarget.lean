import FormalDerivativeCollatz.CoupledPeakEnvelope

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- All words and all ternary unit targets share one deadline and odd count. -/
theorem word_to_target (A m : ℕ) (f : Fin m → Fin 2) {y : ℕ} (hy : y%3 ≠ 0) :
    ∃ w : ℕ, 0 < w ∧ 3 ∣ w ∧ inputWord m (3^A*w-1) = f ∧
      2^(7*(m+1)+wordExtra m)*(y-1) ≤ 3^(m+1)*(w-1) ∧
      3^(m+1)*w ≤ 2^(7*(m+1)+wordExtra m)*y ∧
      ordinary^[8*(m+1)+wordExtra m] w = y ∧ ordinaryOdds (8*(m+1)+wordExtra m) w = m+1 := by
  obtain ⟨x,hx,hd,hl,hf,ho⟩ := balanced_word A m f
  obtain ⟨t,j,hj,he,h₁,h₂⟩ := timed_bridge hy (bridge_input_bound hl ho)
  let w := x+2^(2*m)*(3*t)
  have hp : 0 < w := by unfold w; omega
  have hw : 3 ∣ w := by
    unfold w
    rw [mul_left_comm (2^(2*m))]
    exact dvd_add hd (dvd_mul_right _ _)
  have hwt : inputWord m (3^A*w-1) = f := by
    have e : w = x+2^m*(2^m*(3*t)) := by unfold w; rw [two_mul,pow_add,mul_assoc]
    rw [e,shifted_word_lift hx,hf]
  have hwo : oddSteps (2*m) w = m := (shortcut_lift _ _ _).1.trans ho
  have hwn : shortcut^[2*m] w = shortcut^[2*m] x+3^(m+1)*t := by
    unfold w
    rw [(shortcut_lift _ _ _).2,ho,← mul_assoc,← pow_succ]
  rw [← hwn] at he h₁ h₂
  obtain ⟨hb,hc⟩ := bridge_envelope hp hwo hj he
  obtain ⟨ha,hg⟩ := shortcut_ordinary_counts w (2*m)
  rw [hwo] at ha hg
  rw [show 7*(m+1)+wordExtra m = 2*m+bridgeLength m by unfold wordExtra bridgeLength; omega,
    show 8*(m+1)+wordExtra m = 2*m+m+(bridgeLength m+1) by unfold wordExtra bridgeLength; omega]
  refine ⟨w,hp,hw,hwt,hb,hc,?_,?_⟩
  · rw [add_comm,iterate_add_apply,ha,h₁]
  · rw [ordinaryOdds_concat,ha,hg,h₂]

end FormalDerivativeCollatz.Coupling
