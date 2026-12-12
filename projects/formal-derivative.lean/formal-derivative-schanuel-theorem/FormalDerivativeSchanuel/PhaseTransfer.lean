import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Phase reduction and first differences modulo integral coordinates

The real subspace consists of the Taylor rows. The integer translation
is chosen anew at each phase; it cannot be scaled by a real quotient.
-/

noncomputable section

namespace FormalDerivativeSchanuel.PhaseTransfer

variable {ι : Type*}

/-- Integer translation and a vector from the same real subspace. -/
def Near (L : Submodule ℝ (ι → ℝ)) (v : ι → ℝ) (ε : ℝ) : Prop :=
  ∃ y ∈ L, ∃ m : ι → ℤ, ∀ i, |v i - y i - (m i : ℝ)| ≤ ε

/-- A simultaneous trace reduction, independent of the Taylor rows. -/
def Reduced (v : ι → ℝ) (R ε : ℝ) : Prop :=
  ∀ t : ℝ, ∃ b : ℝ, |b| ≤ R ∧ ∃ m : ι → ℤ,
    ∀ i, |t * v i - b * v i - (m i : ℝ)| ≤ ε

variable {L : Submodule ℝ (ι → ℝ)} {v w : ι → ℝ} {R ε δ E : ℝ}

theorem Near.add (hv : Near L v ε) (hw : Near L w δ) : Near L (v + w) (ε + δ) := by
  obtain ⟨y, hy, m, hm⟩ := hv
  obtain ⟨z, hz, n, hn⟩ := hw
  refine ⟨y + z, L.add_mem hy hz, m + n, fun i => ?_⟩
  simp only [Pi.add_apply, Int.cast_add]
  convert (abs_add_le _ _).trans (add_le_add (hm i) (hn i)) using 2
  ring

/-- Only the real approximation error is multiplied by the phase bound. -/
theorem Reduced.near (hv : Reduced v R ε)
    (hw : w ∈ L) (hvw : ∀ i, |v i - w i| ≤ E) (t : ℝ) :
    Near L (t • v) (ε + R * E) := by
  obtain ⟨b, hb, m, hm⟩ := hv t
  refine ⟨b • w, L.smul_mem b hw, m, fun i => ?_⟩
  have he : |b * (v i - w i)| ≤ R * E := by
    rw [abs_mul]
    exact mul_le_mul hb (hvw i) (abs_nonneg _) ((abs_nonneg _).trans hb)
  simp only [Pi.smul_apply, smul_eq_mul]
  convert (abs_add_le _ _).trans (add_le_add (hm i) he) using 2
  ring

end FormalDerivativeSchanuel.PhaseTransfer
