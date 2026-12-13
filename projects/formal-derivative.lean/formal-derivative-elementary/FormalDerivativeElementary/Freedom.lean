import FormalDerivative.Foundation.Freedom
import FormalDerivative.Algebra.MonoidAlgebra
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Successive observations of the same space and logarithmic comparison
of positive multiplicative quantities. -/
namespace FormalDerivative
open Module LinearMap

namespace Freedom
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

/-- Any readout already determined by the constraints contributes zero. -/
theorem gain_zero_of_le_ker (U : Submodule K V) [FiniteDimensional K U]
    (J : V →ₗ[K] W) (h : U ≤ ker J) : gain U J = 0 := by
  have eq := gain_add_remaining U J
  rw [remaining, inf_eq_left.mpr h] at eq
  exact Nat.add_right_cancel (eq.trans (Nat.zero_add _).symm)

/-- The decoder only needs to be defined on attained observations. -/
theorem determines_iff_decoder {X Y Z : Type*} (f : X → Y) (t : X → Z) :
    Determines f t ↔ ∃ d : Set.range f → Z, ∀ x, d ⟨f x, x, rfl⟩ = t x := by
  constructor
  · intro h
    refine ⟨fun y => t (Classical.choose y.property), fun x => ?_⟩
    exact h (Classical.choose_spec (show f x ∈ Set.range f from ⟨x, rfl⟩))
  · rintro ⟨d, hd⟩ x y hxy
    exact (hd x).symm.trans ((congrArg d (Subtype.ext hxy)).trans (hd y))

instance remaining_finite (U : Submodule K V) [FiniteDimensional K U] (J : V →ₗ[K] W) :
    FiniteDimensional K (remaining U J) :=
  Submodule.finiteDimensional_of_le (show remaining U J ≤ U from inf_le_left)

theorem gain_eq_zero_iff (U : Submodule K V) [FiniteDimensional K U] (J : V →ₗ[K] W) :
    gain U J = 0 ↔ U ≤ ker J := by
  refine ⟨fun h x hx => ?_, gain_zero_of_le_ker U J⟩
  have hr : range (J.domRestrict U) = ⊥ := Submodule.finrank_eq_zero.mp h
  have hm : J x ∈ range (J.domRestrict U) := ⟨⟨x, hx⟩, rfl⟩
  rw [hr] at hm
  exact hm

theorem gain_mono {U U' : Submodule K V} [FiniteDimensional K U] [FiniteDimensional K U']
    (h : U ≤ U') (J : V →ₗ[K] W) : gain U J ≤ gain U' J := by
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨x.val, h x.property⟩, rfl⟩

section Target
variable {Z : Type*} [AddCommGroup Z] [Module K Z]
  (U : Submodule K V) (J : V →ₗ[K] W) (T : V →ₗ[K] Z)

/-- The translate need not lie in the direction space. -/
theorem determines_affine_iff (a : V) :
    Determines (fun x : U => J (a + x)) (fun x : U => T (a + x)) ↔
      remaining U J ≤ ker T := by
  constructor
  · intro h x hx
    obtain ⟨hu, hj⟩ := mem_remaining.mp hx
    have he := h (x := ⟨x, hu⟩) (y := 0) (by simp [hj])
    simpa [mem_ker] using he
  · intro h x y hxy
    have hj : J (x : V) = J (y : V) := by simpa using hxy
    have ht : T ((x : V) - y) = 0 :=
      h (mem_remaining.mpr ⟨U.sub_mem x.property y.property, by rw [map_sub, hj, sub_self]⟩)
    rw [map_sub, sub_eq_zero] at ht
    simpa only [map_add] using congrArg (T a + ·) ht

variable [FiniteDimensional K U]

/-- The amount of target variation resolved by observing J. -/
noncomputable def targetGain : ℕ := gain U T - gain (remaining U J) T

theorem targetGain_add_residual :
    targetGain U J T + gain (remaining U J) T = gain U T :=
  Nat.sub_add_cancel (gain_mono (U := remaining U J) (U' := U) inf_le_left T)

theorem determines_iff_residual_zero (a : V) :
    Determines (fun x : U => J (a + x)) (fun x : U => T (a + x)) ↔
      gain (remaining U J) T = 0 :=
  (determines_affine_iff U J T a).trans (gain_eq_zero_iff _ _).symm

/-- Counting the same joint kernel in either order exchanges the two roles. -/
theorem targetGain_comm : targetGain U J T = targetGain U T J := by
  have h : remaining (remaining U J) T = remaining (remaining U T) J := by
    unfold remaining
    rw [inf_assoc, inf_comm (ker J), ← inf_assoc]
  have hj := gain_add_remaining U J
  have ht := gain_add_remaining U T
  have hjt := gain_add_remaining (remaining U J) T
  have htj := gain_add_remaining (remaining U T) J
  rw [h] at hjt
  unfold targetGain
  omega

theorem targetGain_le_gain : targetGain U J T ≤ gain U J := by
  rw [targetGain_comm]
  exact Nat.sub_le _ _

end Target

/-- Only variation of the target, not total rank, is budgeted here. -/
theorem cumulative_targetGain {Y : ℕ → Type*} [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
    (U : ℕ → Submodule K V) [∀ i, FiniteDimensional K (U i)]
    (J : ∀ i, V →ₗ[K] Y i) (h : ∀ i, U (i+1) = remaining (U i) (J i))
    (T : V →ₗ[K] W) (n : ℕ) :
    (∑ i ∈ Finset.range n, targetGain (U i) (J i) T) + gain (U n) T = gain (U 0) T := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : gain (U (n+1)) T = gain (remaining (U n) (J n)) T := by
      unfold gain
      rw [h n]
    rw [Finset.sum_range_succ, add_assoc, step, targetGain_add_residual, ih]

/-- Different stages may take values in different spaces. -/
theorem cumulative {Y : ℕ → Type*} [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
    (U : ℕ → Submodule K V) [∀ i, FiniteDimensional K (U i)]
    (J : ∀ i, V →ₗ[K] Y i) (h : ∀ i, U (i+1) = remaining (U i) (J i)) (n : ℕ) :
    (∑ i ∈ Finset.range n, gain (U i) (J i)) + finrank K (U n) = finrank K (U 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, h n, gain_add_remaining, ih]

/-- Every *attained* affine fiber is a translate of the residual space. -/
def fiberEquiv (U : Submodule K V) (J : V →ₗ[K] W) (v : U) :
    {x : U // J x = J v} ≃ remaining U J where
  toFun x := ⟨(x.val : V) - v, (mem_remaining).mpr
    ⟨U.sub_mem x.val.property v.property, by rw [map_sub, x.property, sub_self]⟩⟩
  invFun y := ⟨⟨y.val + v, U.add_mem (mem_remaining.mp y.property).1 v.property⟩, by
    change J (y.val + v) = _
    rw [map_add, (mem_remaining.mp y.property).2, zero_add]⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; exact sub_add_cancel _ _
  right_inv y := by apply Subtype.ext; exact add_sub_cancel_right _ _

/-- For a uniform input this gives exactly q^gain equiprobable answers. -/
theorem fiber_count [Finite K] (U : Submodule K V) [FiniteDimensional K U]
    (J : V →ₗ[K] W) (v : U) :
    Nat.card K ^ gain U J * Nat.card {x : U // J x = J v} = Nat.card U := by
  rw [Nat.card_congr (fiberEquiv U J v), Module.natCard_eq_pow_finrank (K := K)
    (V := remaining U J), ← pow_add, gain_add_remaining, Module.natCard_eq_pow_finrank
    (K := K) (V := U)]

/-- Logarithmic loss of candidates at every attained answer. It is also the
information content of that answer when the input is uniform on the fiber. -/
theorem log_fiber_loss [Finite K] (U : Submodule K V) [FiniteDimensional K U]
    (J : V →ₗ[K] W) (v : U) :
    Real.log (Nat.card U) - Real.log (Nat.card {x : U // J x = J v}) =
      gain U J * Real.log (Nat.card K) := by
  rw [Nat.card_congr (fiberEquiv U J v), Module.natCard_eq_pow_finrank (K := K)
    (V := remaining U J), Module.natCard_eq_pow_finrank (K := K) (V := U),
    ← gain_add_remaining U J, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow,
    Nat.cast_add, add_mul, add_sub_cancel_right]

/-- A repeated weighted derivative gives no new information even if the
monoid algebra is infinite dimensional: only the surviving space is finite. -/
theorem repeat_weight {M : Type*} [Monoid M] (ℓ : LogMap M K)
    (U : Submodule K (MonoidAlgebra K M))
    [FiniteDimensional K (remaining U (weightedDerivation (fun x => (ℓ x).toAdd)))] :
    gain (remaining U (weightedDerivation (fun x => (ℓ x).toAdd)))
      (weightedDerivation (fun x => (ℓ x).toAdd)) = 0 :=
  gain_zero_of_le_ker _ _ inf_le_right

end Freedom

namespace LogMap
variable {M : Type*} [Monoid M]

/-- Positive multiplicative measurements give logarithmic weights without
choosing a factorization of the underlying objects. -/
noncomputable def ofPositive (φ : M →* ℝ) (hp : ∀ x, 0 < φ x) : LogMap M ℝ where
  toFun x := Multiplicative.ofAdd (Real.log (φ x))
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul φ, Real.log_mul (hp x).ne' (hp y).ne']
    rfl

theorem ofPositive_monotone {φ : M →* ℝ} (hp : ∀ x, 0 < φ x) {R : M → M → Prop}
    (h : ∀ ⦃x y⦄, R x y → φ x ≤ φ y) : (ofPositive φ hp).MonotoneFor R := by
  intro x y hxy
  exact Real.log_le_log (hp x) (h hxy)

end LogMap
end FormalDerivative
