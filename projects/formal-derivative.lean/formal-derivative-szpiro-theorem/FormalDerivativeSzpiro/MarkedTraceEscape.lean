import FormalDerivativeSzpiro.MarkedTraceFreshCost

/-! A fixed finite list of places cannot account for a persistent trace violation. Keep the archimedean term for general fields and remove it on the rational Fermat orbit. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

open Filter
variable {K : Type*} [Field K] [NumberField K]

theorem trace_escape (u : ℕ → K) (hu : ∀ i, u (i+1) = (u i)^2)
    (hn : ∀ i, (u i)^2-1 ≠ 0) (hp : ∀ i, (u i)^2+1 ≠ 0) (δ : ℝ)
    (h : ∀ C : ℝ, ∃ n, traceSupport (u n) + δ * logHeight₁ (u n) + C <
      tracePairMass (traceTransform (u n))) (S : Finset (Place K)) :
    ∃ᶠ n : ℕ in atTop, δ/2 * logHeight₁ (u n) <
      inverseArch ((u n)^2+1) + freshMass S ((u n)^2+1) + logHeight₁ (2:K) +
        (2 * traceCost K + chartRad (2:K)⁻¹) := by
  have he := fresh_mass_avoids (fun i => (u i)^2) (fun i => by rw [hu]) hp S
  refine ((trace_orbit_obstruction u hu hn hp δ h).and_eventually he).mono ?_
  rintro n ⟨hl,hr⟩
  rw [hr]
  exact hl.trans_le (add_le_add_left (fresh_global_cost (hp n)) _)

theorem trace_fermat_escape (δ : ℝ)
    (h : ∀ C : ℝ, ∃ n : ℕ,
      let x := (2:ℚ)^((2:ℕ)^n)
      traceSupport x + δ * logHeight₁ x + C < tracePairMass (traceTransform x))
    (S : Finset (Place ℚ)) :
    ∃ᶠ n : ℕ in atTop, δ/2 * logHeight₁ ((2:ℚ)^((2:ℕ)^n)) <
      freshMass S ((2:ℚ)^((2:ℕ)^(n+1))+1) + logHeight₁ (2:ℚ) +
        (2 * traceCost ℚ + chartRad (2:ℚ)⁻¹) := by
  let f := fun n : ℕ => (2:ℚ)^((2:ℕ)^(n+1))
  have hu (n : ℕ) : f (n+1) = (f n)^2 := by unfold f; rw [pow_succ (2:ℕ) (n+1),pow_mul]
  have hp (n : ℕ) : f n + 1 ≠ 0 := by unfold f; positivity
  have he := fresh_mass_avoids f hu hp S
  refine ((trace_fermat_obstruction δ h).and_eventually he).mono ?_
  rintro n ⟨hl,hr⟩
  have hcost := fresh_rational_cost (show 1 ≤ f n + 1 by
    exact le_add_of_nonneg_left (by unfold f; positivity))
  rw [← hr] at hcost
  exact hl.trans_le (add_le_add_left hcost _)

end FormalDerivative.Szpiro.FieldProfile.Line
