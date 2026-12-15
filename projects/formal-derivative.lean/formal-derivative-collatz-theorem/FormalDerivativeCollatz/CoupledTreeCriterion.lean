import FormalDerivativeCollatz.CoupledTreeRatio

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

theorem forkMass_iff_escape {x : ℕ} (hx : 0 < x) {q : ℝ} (hq : 0 ≤ q)
    (hb : 31 < exp (q * log 32)) :
    Summable (fun t => forkMass x t q) ↔ Injective (fun t : ℕ => shortcut^[t] x) := by
  refine ⟨fun h => ?_, fun hi => forkMass_summable hx hi hq hb⟩
  by_contra hn
  obtain ⟨K, hk⟩ := repeat_odd_fork_gap hx hn (log 3)
  obtain ⟨N, he⟩ := eventually_atTop.mp (h.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨t, ht, ho⟩ := late_odd_input hx (max K N)
  have ha : forkMass x t q < 1 := he t (by omega)
  simp only [forkMass, ho, ↓reduceIte] at ha
  exact ha.not_ge (Real.one_le_exp_iff.mpr (mul_nonneg hq
    (by linarith [hk t (by omega : K ≤ t)])))

theorem integerCollatz_iff_forkMass {q : ℝ} (hq : 0 ≤ q) (hb : 31 < exp (q * log 32)) :
    IntegerCollatz ↔ OnlyUnitCycle ∧ ∀ x : ℕ, 0 < x → ¬ Summable (fun t => forkMass x t q) := by
  rw [integerCollatz_iff_escape_and_cycles, and_comm, no_escape_iff_no_slopeOptimal]
  apply and_congr_right
  intro _
  constructor
  · intro hn x hx h
    obtain ⟨y, _, _, _, hy⟩ := escape_has_slopeOptimal hx ((forkMass_iff_escape hx hq hb).mp h)
    exact hn ⟨y, hy⟩
  · rintro hall ⟨y, hy⟩
    exact hall y hy.1 (forkMass_summable hy.1 hy.injective hq hb)

theorem forkMass_one {x : ℕ} (hx : 0 < x) :
    Summable (fun t => forkMass x t 1) ↔ Injective (fun t : ℕ => shortcut^[t] x) := by
  apply forkMass_iff_escape hx zero_le_one
  rw [one_mul, Real.exp_log (by norm_num)]
  norm_num

end FormalDerivativeCollatz.Coupling
