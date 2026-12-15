import FormalDerivativeCollatz.CoupledSlopeFinite

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Every prefix attains the largest derivative among all positive paths
ending there. Both the length and the number of odd inputs may vary. -/
def SlopeOptimal (y : ℕ) : Prop :=
  0 < y ∧ ∀ v s t : ℕ, 0 < v → shortcut^[s] v = shortcut^[t] y → gain v s ≤ gain y t

theorem meetGains_max {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun r : ℕ => shortcut^[r] x)) :
    ∃ d ∈ meetGains x, ∀ e ∈ meetGains x, e ≤ d := by
  classical
  have hf := meetGains_finite_above hx hi 0
  have hz : (0:ℝ) ∈ hf.toFinset := hf.mem_toFinset.mpr ⟨meetGains_zero hx, Set.mem_Ici.mpr le_rfl⟩
  let d := hf.toFinset.max' ⟨0, hz⟩
  have hd : d ∈ meetGains x ∩ Set.Ici 0 :=
    hf.mem_toFinset.mp (Finset.max'_mem _ _)
  refine ⟨d, hd.1, fun e he => ?_⟩
  rcases le_total e 0 with h|h
  · exact h.trans hd.2
  · exact Finset.le_max' _ _ (hf.mem_toFinset.mpr ⟨he, h⟩)

/-- One maximizer in the entire meeting class works simultaneously at
every endpoint, including those before its meeting with the reference. -/
theorem escape_has_slopeOptimal {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun r : ℕ => shortcut^[r] x)) :
    ∃ y t s : ℕ, shortcut^[t] x = shortcut^[s] y ∧ SlopeOptimal y := by
  obtain ⟨_, ⟨y, t, s, hy, hm, rfl⟩, hmax⟩ := meetGains_max hx hi
  refine ⟨y, t, s, hm, hy, fun v b a hv he => ?_⟩
  obtain ⟨hk, hd⟩ := gain_meet_comp hm he.symm
  have hl := hmax _ ⟨v, t+a, b+s, hv, hk, rfl⟩
  linarith

end FormalDerivativeCollatz.Coupling
