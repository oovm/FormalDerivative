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

/-- A first difference can be approximated at all phases even when u
is tiny. Only the real Taylor error E is divided by |u|: the lower
term is approximated afresh at the phase -b/u. -/
theorem Reduced.difference (hv : Reduced v R ε)
    {p : ι → ℝ} (hp : ∀ t : ℝ, Near L (t • p) δ)
    {u : ℝ} (hu : u ≠ 0) (hw : w ∈ L)
    (hvw : ∀ i, |p i + u * v i - w i| ≤ E) (t : ℝ) :
    Near L (t • v) (ε + δ + (R / |u|) * E) := by
  obtain ⟨b, hb, m, hm⟩ := hv t
  let a := b / u
  have ha : a * u = b := div_mul_cancel₀ b hu
  have hbound : |a| ≤ R / |u| := by
    rw [show a = b / u from rfl, abs_div]
    exact div_le_div_of_nonneg_right hb (abs_nonneg _)
  obtain ⟨z, hz, n, hn⟩ := hp (-a)
  refine ⟨z + a • w, L.add_mem hz (L.smul_mem a hw), m + n, fun i => ?_⟩
  have hlast : |a * (p i + u * v i - w i)| ≤ R / |u| * E := by
    rw [abs_mul]
    exact mul_le_mul hbound (hvw i) (abs_nonneg _) ((abs_nonneg _).trans hbound)
  have hsum := (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (hm i) (hn i))) hlast)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add] at hsum ⊢
  rw [← ha] at hsum
  convert hsum using 2
  ring

end FormalDerivativeSchanuel.PhaseTransfer
