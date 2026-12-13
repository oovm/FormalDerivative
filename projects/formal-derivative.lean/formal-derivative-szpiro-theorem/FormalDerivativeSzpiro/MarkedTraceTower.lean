import FormalDerivativeSzpiro.MarkedTraceIteration

/-! An unbounded trace excess on a single squaring orbit forces infinitely many individual new factors to pay a linear height cost. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

open Filter
variable {K : Type*} [Field K] [NumberField K]

theorem trace_orbit_obstruction (u : ℕ → K) (hu : ∀ n, u (n+1) = (u n)^2)
    (hn : ∀ n, (u n)^2-1 ≠ 0) (hp : ∀ n, (u n)^2+1 ≠ 0) (δ : ℝ)
    (h : ∀ C : ℝ, ∃ n, traceSupport (u n) + δ * logHeight₁ (u n) + C <
      tracePairMass (traceTransform (u n))) :
    ∃ᶠ n : ℕ in atTop, δ/2 * logHeight₁ (u n) <
      repeatMass ((u n)^2+1)⁻¹ + (2 * traceCost K + chartRad (2:K)⁻¹) := by
  let E := fun n => tracePairMass (traceTransform (u n)) - δ * logHeight₁ (u n)
  by_contra hf
  have hev : ∀ᶠ n : ℕ in atTop, repeatMass ((u n)^2+1)⁻¹ +
      (2 * traceCost K + chartRad (2:K)⁻¹) ≤ δ/2 * logHeight₁ (u n) := by
    simpa only [not_frequently,not_lt] using hf
  obtain ⟨m,hm⟩ := eventually_atTop.mp hev
  have hs (n : ℕ) (hN : m ≤ n) : E (n+1) ≤ E n := by
    have hi := trace_iteration (hn n) (hp n) (by rw [← hu]; exact hp (n+1))
    have hh := hm (n+1) (by omega)
    rw [hu,logHeight₁_pow] at hh
    push_cast at hh
    unfold E
    rw [hu,logHeight₁_pow]
    push_cast
    linarith only [hh,hi]
  have htail (n : ℕ) (hN : m ≤ n) : E n ≤ E m := by
    induction n,hN using Nat.le_induction with
    | base => exact le_rfl
    | succ n hN ih => exact (hs n hN).trans ih
  let C := ∑ i ∈ Finset.range (m+1), |E i|
  obtain ⟨n,hbad⟩ := h C
  have hi (i : ℕ) (hle : i ≤ m) : E i ≤ C :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |E j|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega)))
  have he : E n ≤ C := by
    rcases le_total n m with hle|hle
    · exact hi n hle
    · exact (htail n hle).trans (hi m le_rfl)
  have ht : 0 ≤ traceSupport (u n) := add_nonneg (chartRad_nonneg _) (chartRad_nonneg _)
  unfold E at he
  linarith only [he,hbad,ht]

theorem trace_fermat_obstruction (δ : ℝ)
    (h : ∀ C : ℝ, ∃ n : ℕ,
      let x := (2:ℚ)^((2:ℕ)^n)
      traceSupport x + δ * logHeight₁ x + C < tracePairMass (traceTransform x)) :
    ∃ᶠ n : ℕ in atTop, δ/2 * logHeight₁ ((2:ℚ)^((2:ℕ)^n)) <
      repeatMass ((2:ℚ)^((2:ℕ)^(n+1))+1)⁻¹ + (2 * traceCost ℚ + chartRad (2:ℚ)⁻¹) := by
  let u := fun n : ℕ => (2:ℚ)^((2:ℕ)^n)
  have hu (n : ℕ) : u (n+1) = (u n)^2 := by unfold u; rw [pow_succ (2:ℕ),pow_mul]
  have hh (n : ℕ) : 1 < u n := one_lt_pow₀ (by norm_num) (by positivity)
  have hn (n : ℕ) : (u n)^2-1 ≠ 0 := by rw [← hu]; exact (sub_pos.mpr (hh _)).ne'
  have hp (n : ℕ) : (u n)^2+1 ≠ 0 := by positivity
  refine (trace_orbit_obstruction u hu hn hp δ h).mono fun n hn' => ?_
  rw [← hu] at hn'
  exact hn'

end FormalDerivative.Szpiro.FieldProfile.Line
