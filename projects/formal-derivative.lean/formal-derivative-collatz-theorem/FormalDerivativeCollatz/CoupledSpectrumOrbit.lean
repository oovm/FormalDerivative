import FormalDerivativeCollatz.CoupledSpectrumWeight

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

abbrev OrbitSpectrum (x : ℕ) := SpectrumIndex (fun t : ℕ => shortcut^[t] x)

/-- Weight of one realized arrival clock relative to the main path,
including the last edge from each side. -/
noncomputable def relativeClock (x : ℕ) (q : ℝ) (p : OrbitSpectrum x) : ℝ :=
  exp (q * (clockGain p.val.2 - log 3 - gain x p.val.1))

theorem orbit_spectrum_summable {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun t : ℕ => shortcut^[t] x))
    {q : ℝ} (hq : 0 ≤ q) (hb : 31 < exp (q * log 32)) :
    Summable (relativeClock x q) := by
  have hh := spine_spectrum_summable (escape_spine hi) hi (fun i => ⟨i, rfl⟩) hq hb
  have h := hh.mul_left (exp (q * (log x + joinError 0 + log 4 - log 3)))
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) ?_ h
  intro p
  change relativeClock x q p ≤ exp _ * normalizedClock _ _ _
  rw [relativeClock, normalizedClock, ← exp_add, exp_le_exp, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hq
  let t := p.val.1
  have hu := shortcut_pos_iterate hx t
  have hl := log_le_log (by positivity : (0:ℝ) < ↑(3*shortcut^[t] x+1 : ℕ))
    (by exact_mod_cast (show 3*shortcut^[t] x + 1 ≤ 4*shortcut^[t] x by omega) :
      (↑(3*shortcut^[t] x+1 : ℕ) : ℝ) ≤ 4 * ↑(shortcut^[t] x))
  rw [log_mul (by norm_num) (by positivity)] at hl
  have he := pathError_tail (p := 0) (t := t) hx hi.injOn
    (fun j _ => by rw [pow_zero]; exact shortcut_pos_iterate hx j)
  unfold pathError at he
  unfold gain
  dsimp [t] at *
  linarith

end FormalDerivativeCollatz.Coupling
