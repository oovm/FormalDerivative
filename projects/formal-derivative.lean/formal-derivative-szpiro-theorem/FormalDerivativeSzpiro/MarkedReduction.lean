import FormalDerivativeSzpiro.MarkedSeparated
import FormalDerivativeSzpiro.FieldTwist

/-! Simultaneous reduction of the marked configuration. The exceptional
places may depend on the finite configuration, not on a chosen pair. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]
open IsDedekindDomain Filter
variable {ι : Type*}

/-- Adjoin the two finite marks to a configuration in the affine chart. -/
def nodes {R : Type*} [Zero R] [One R] (z : ι → R) : Option (Option ι) → R
  | none => 0
  | some none => 1
  | some (some i) => z i

theorem nodes_injective {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {z : ι → R} (hz : Function.Injective z) (h0 : ∀ i, z i ≠ 0) (h1 : ∀ i, z i ≠ 1) :
    Function.Injective (nodes z) := by
  have h : (1 : R) ≠ 0 := NeZero.ne 1
  rintro (_|(_|i)) (_|(_|j)) he <;>
    simp only [nodes] at he
  all_goals first
    | rfl
    | exact (h he).elim
    | exact (h he.symm).elim
    | exact (h0 _ he).elim
    | exact (h0 _ he.symm).elim
    | exact (h1 _ he).elim
    | exact (h1 _ he.symm).elim
    | exact congrArg some (congrArg some (hz he))

variable [NumberField K]

/-- All pairwise differences, including contacts with the marks, become
units at once. The lift is to the local ring itself. -/
theorem good_models [Finite ι] {x : ι → K} (hx : Function.Injective x) (o : ι) (ho : x o = 0) :
    ∀ᶠ P : HeightOneSpectrum (𝓞 K) in cofinite,
      ∃ y : ι → (P.valuation K).valuationSubring, (∀ i, (y i : K) = x i) ∧
        ∀ i j, i ≠ j → IsUnit (y i - y j) := by
  have hd : ∀ᶠ P : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ i j, i ≠ j → P.valuation K (x i - x j) = 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hij => (hij h).elim
    have he : ∀ᶠ P : HeightOneSpectrum (𝓞 K) in cofinite,
        P.valuation K (x i - x j) = 1 :=
      eventually_cofinite.mpr (finite_nonunit (sub_ne_zero.mpr (hx.ne h)))
    exact he.mono fun _ hp _ => hp
  filter_upwards [hd] with P hp
  have hi (i : ι) : P.valuation K (x i) ≤ 1 := by
    by_cases h : i = o
    · simp [h, ho]
    · simpa only [ho, sub_zero] using (hp i o h).le
  refine ⟨fun i => ⟨x i, hi i⟩, fun _ => rfl, fun i j hij => ?_⟩
  exact (Valuation.integer.integers (P.valuation K)).isUnit_iff_valuation_eq_one.mpr (hp i j hij)

theorem injective_reduction {A R : Type*} [CommRing A] [CommRing R] [Nontrivial R]
    {y : ι → A} (hy : ∀ i j, i ≠ j → IsUnit (y i - y j)) (f : A →+* R) :
    Function.Injective (f ∘ y) := by
  intro i j hij
  by_contra h
  apply ((hy i j h).map f).ne_zero
  rw [map_sub, sub_eq_zero]
  exact hij

/-- Choose the sequence before its length and the prime. -/
theorem bad_models {δ : ℝ} (hδ : 0 ≤ δ) (hb : ¬ SwitchBound K δ)
    {S : Set K} (hS : S.Finite) (B M b : ℝ) :
    ∃ z : ℕ → K, (∀ i, badPoint δ B S (z i) ∧ M < markedHeight (z i)) ∧
      (∀ i j, i < j → b * markedHeight (z i) < markedHeight (z j)) ∧
      ∀ n : ℕ, ∀ᶠ P : HeightOneSpectrum (𝓞 K) in cofinite,
        ∃ y : Option (Option (Fin n)) → (P.valuation K).valuationSubring,
          (∀ i, (y i : K) = nodes (fun j : Fin n => z j) i) ∧
          ∀ i j, i ≠ j → IsUnit (y i - y j) := by
  obtain ⟨z, hz, hinj, hgap⟩ := bad_sequence hδ hb hS B M b
  refine ⟨z, hz, hgap, fun n => ?_⟩
  have he : Function.Injective (fun i : Fin n => z i) := hinj.comp Fin.val_injective
  exact good_models (nodes_injective he (fun i => (hz i).1.2.1)
    (fun i => (hz i).1.2.2.1)) none rfl

end FormalDerivative.Szpiro.FieldProfile.Line
