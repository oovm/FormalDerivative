import FormalDerivativeRiemann.SplitSectionGap

/-!
# 局部截面相加后与整体截面空间的交
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]


/-- 只在 S 内检查截面条件。 -/
noncomputable def partialSections (S : Set (Place F K)) (D : Place F K →₀ ℤ) :
    Submodule F K where
  carrier := {x | ∀ P ∈ S, orderAtLeast F K P (-(D P)) x}
  zero_mem' := fun _ _ => Or.inl rfl
  add_mem' := fun hx hy P hp => (hx P hp).add (hy P hp)
  smul_mem' := by
    intro c x hx P hp
    rw [Algebra.smul_def]
    by_cases hc : c = 0
    · exact Or.inl (by rw [hc, map_zero, zero_mul])
    have h : orderAtLeast F K P 0 (algebraMap F K c) :=
      Or.inr (by rw [trueDivisorFinsupp_const F K hc]; simp)
    simpa only [zero_add] using h.mul (hx P hp)

variable {D A B : Place F K →₀ ℤ} {P : Place F K} {x : K}

theorem partialSections_apply {S : Set (Place F K)} (h : x ∈ partialSections F K S D)
    (hp : P ∈ S) : orderAtLeast F K P (-(D P)) x := h P hp

theorem partialSections_mono {S : Set (Place F K)} (h : ∀ R ∈ S, D R ≤ A R) :
    partialSections F K S D ≤ partialSections F K S A := by
  intro x hx R hr
  exact (partialSections_apply F K hx hr).weaken (neg_le_neg (h R hr))

theorem partialSections_inter (S : Set (Place F K)) (D : Place F K →₀ ℤ) :
    partialSections F K S D ⊓ partialSections F K Sᶜ D = trueRiemannRochSpace F K D := by
  ext x
  by_cases hz : x = 0
  · simp [hz]
  rw [mem_trueRiemannRochSpace_iff F K hz, Submodule.mem_inf]
  constructor
  · rintro ⟨ha, hb⟩ R
    have h : orderAtLeast F K R (-(D R)) x := by
      by_cases hr : R ∈ S
      · exact ha R hr
      · exact hb R hr
    have ht := h.resolve_left hz
    omega
  · intro h
    have hl (R) : orderAtLeast F K R (-(D R)) x := Or.inr (by have := h R; omega)
    exact ⟨fun R _ => hl R, fun R _ => hl R⟩

noncomputable def splitSections (P : Place F K) (D : Place F K →₀ ℤ) : Submodule F K :=
  partialSections F K {P} D ⊔ partialSections F K {P}ᶜ D

theorem splitSections_mono (P : Place F K) (h : D ≤ A) :
    splitSections F K P D ≤ splitSections F K P A :=
  sup_le_sup (partialSections_mono F K (fun R _ => h R))
    (partialSections_mono F K (fun R _ => h R))

/-- 若 f = a + b 满足总预算，a 在 P、b 在其余点已经满足 D，
则另一个分量的预算也被 f 与 D 约束。 -/
theorem splitSections_inter (D : Place F K →₀ ℤ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (ha' : ∀ R, R ≠ P → A R = 0) (hb' : B P = 0) :
    trueRiemannRochSpace F K (D+A+B) ⊓ splitSections F K P D =
      trueRiemannRochSpace F K (D+A) ⊔ trueRiemannRochSpace F K (D+B) := by
  let S : Set (Place F K) := {P}
  have h1 : partialSections F K S (D+A+B) = partialSections F K S (D+A) := by
    have he (R : Place F K) (hr : R ∈ S) : (D+A+B) R = (D+A) R := by
      have : R = P := hr
      rw [this, Finsupp.add_apply, hb', add_zero]
    exact le_antisymm (partialSections_mono F K (fun R hr => (he R hr).le))
      (partialSections_mono F K (fun R hr => (he R hr).ge))
  have h2 : partialSections F K Sᶜ (D+A+B) = partialSections F K Sᶜ (D+B) := by
    have he (R : Place F K) (hr : R ∈ Sᶜ) : (D+A+B) R = (D+B) R := by
      simp only [Finsupp.add_apply, ha' R hr, add_zero]
    exact le_antisymm (partialSections_mono F K (fun R hr => (he R hr).le))
      (partialSections_mono F K (fun R hr => (he R hr).ge))
  have h3 : partialSections F K S (D+B) = partialSections F K S D := by
    have he (R : Place F K) (hr : R ∈ S) : (D+B) R = D R := by
      have : R = P := hr
      rw [this, Finsupp.add_apply, hb', add_zero]
    exact le_antisymm (partialSections_mono F K (fun R hr => (he R hr).le))
      (partialSections_mono F K (fun R hr => (he R hr).ge))
  have h4 : partialSections F K Sᶜ (D+A) = partialSections F K Sᶜ D := by
    have he (R : Place F K) (hr : R ∈ Sᶜ) : (D+A) R = D R := by
      rw [Finsupp.add_apply, ha' R hr, add_zero]
    exact le_antisymm (partialSections_mono F K (fun R hr => (he R hr).le))
      (partialSections_mono F K (fun R hr => (he R hr).ge))
  rw [← partialSections_inter F K S, ← partialSections_inter F K S,
    ← partialSections_inter F K S, h1, h2, h3, h4]
  have ha0 : partialSections F K S D ≤ partialSections F K S (D+A) :=
    partialSections_mono F K (fun R _ => (show D ≤ D+A from le_add_of_nonneg_right ha) R)
  have hb0 : partialSections F K Sᶜ D ≤ partialSections F K Sᶜ (D+B) :=
    partialSections_mono F K (fun R _ => (show D ≤ D+B from le_add_of_nonneg_right hb) R)
  refine le_antisymm ?_ (sup_le (le_inf (inf_le_inf_left _ hb0) (inf_le_right.trans le_sup_right))
    (le_inf (inf_le_inf_right _ ha0) (inf_le_left.trans le_sup_left)))
  rintro f ⟨⟨hf, hg⟩, h⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp h
  refine Submodule.mem_sup.mpr ⟨y, ⟨?_, hy⟩, x, ⟨hx, ?_⟩, add_comm _ _⟩
  · simpa using (partialSections F K S (D+A)).sub_mem hf (ha0 hx)
  · simpa using (partialSections F K Sᶜ (D+B)).sub_mem hg (hb0 hy)

end FormalDerivativeRiemann.GeneralFunctionField
