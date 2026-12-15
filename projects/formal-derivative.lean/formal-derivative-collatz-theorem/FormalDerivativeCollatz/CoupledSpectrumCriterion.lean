import FormalDerivativeCollatz.CoupledSpectrumOrbit

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- In the repeating case even the empty path at the other predecessor
contributes at least one at each sufficiently late odd visit. -/
theorem orbit_spectrum_iff {x : ℕ} (hx : 0 < x) {q : ℝ} (hq : 0 ≤ q)
    (hb : 31 < exp (q * log 32)) :
    Summable (relativeClock x q) ↔ Injective (fun t : ℕ => shortcut^[t] x) := by
  refine ⟨fun h => ?_, fun hi => orbit_spectrum_summable hx hi hq hb⟩
  by_contra hn
  obtain ⟨K, hk⟩ := repeat_gain_decay hx hn (-log 3)
  obtain ⟨t, ht, ho⟩ := late_odd_samples hx K
  let f : ℕ → OrbitSpectrum x := fun i =>
    ⟨(t i, 0, 0), (ho i).2, 3*shortcut^[t i] x+1, Nat.succ_pos _, rfl, rfl⟩
  have hf : Injective f := fun _ _ he => ht.injective (congrArg (fun p => p.val.1) he)
  have hd := (h.comp_injective hf).tendsto_atTop_zero
  obtain ⟨i, hi⟩ := (hd.eventually (gt_mem_nhds zero_lt_one)).exists
  change exp (q * (clockGain (0,0) - log 3 - gain x (t i))) < 1 at hi
  have h0 : clockGain (0,0) = 0 := by simp [clockGain]
  exact hi.not_ge (Real.one_le_exp_iff.mpr (mul_nonneg hq
    (by linarith [hk (t i) (ho i).1])))

theorem integerCollatz_iff_spectrum {q : ℝ} (hq : 0 ≤ q) (hb : 31 < exp (q * log 32)) :
    IntegerCollatz ↔ OnlyUnitCycle ∧ ∀ x : ℕ, 0 < x → ¬ Summable (relativeClock x q) := by
  rw [integerCollatz_iff_forkMass hq hb]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [orbit_spectrum_iff hx hq hb, forkMass_iff_escape hx hq hb]

end FormalDerivativeCollatz.Coupling
