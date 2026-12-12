import FormalDerivativeRiemann.GoodProjectionPlace

/-!
# 剩余除子的固定例外预算与非对角位置
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset PowerSeries
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {F K} {P : Place F K} {a b : ℤ} {x y : K} {m : ℕ}

open Filter

variable (F K)

theorem residual_le_pullback {r : ℕ} (hr : 0 < r) (P : Place F K) :
    residualPlaceDivisor F K hr P ≤ projectionPullback F K r P := by
  rw [residualPlaceDivisor, Finsupp.sub_apply, sub_le_self_iff]
  by_cases hp : P ∈ Set.range (AllowedPlace.place F K (n := r))
  · obtain ⟨A, rfl⟩ := hp
    rw [fixedPlaceDivisor_apply]
    split <;> simp
  · rw [fixedPlaceDivisor, boundedDivisor, Finsupp.mapDomain_of_notMem_range _ _ hp]

theorem pullback_of_residual_pos {r : ℕ} (hr : 0 < r) (p : FinitePlace F K)
    (hp : 0 < residualPlaceDivisor F K hr (.inl p)) :
    projectionPullback F K r (.inl p) = (p.asIdeal.ramificationIdx F[X] : ℤ) := by
  have hz := hp.trans_le (residual_le_pullback F K hr _)
  apply projectionPullback_inl_ramification F K hr p
  by_contra hm
  have hnd : ¬ p.asIdeal ∣ Ideal.span {projectionElement F K r} := by
    intro hd
    exact hm ((Ideal.dvd_iff_le.mp hd) (Ideal.subset_span (Set.mem_singleton _)))
  rw [projectionPullback_inl F K hr, multiplicity_eq_zero_of_not_dvd hnd] at hz
  simp at hz

variable {F K}

/-- 有限坏点按分歧指数计费，无穷远由固定纤维覆盖。其余每一重都在非对角分支。 -/
theorem residual_exception_budget (b : PowerBasis F⟮X⟯ K) {good : Place F K → Prop}
    (hg : ∀ᶠ P in cofinite, good P) :
    ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧
      ∀ r (hr : 0 < r) (P : Place F K), residualPlaceDivisor F K hr P ≤ D P ∨
        (residualPlaceDivisor F K hr P = 1 ∧ good P ∧
         orderAtLeast F K P 1 ((functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K) ∧
         ¬ orderAtLeast F K P 1 (b.gen^(Fintype.card F ^ r) - b.gen)) := by
  let S := (eventually_cofinite.mp (hg.and (cofinite_projection_regular b))).toFinset
  let w : Place F K → ℕ := Sum.elim (fun p => p.asIdeal.ramificationIdx F[X]) (fun _ => 0)
  let E : Place F K →₀ ℤ := ∑ p ∈ S, Finsupp.single p (w p : ℤ)
  have he (P : Place F K) : E P = if P ∈ S then (w P : ℤ) else 0 := by
    simp [E, Finsupp.single_apply]
  have he0 (P : Place F K) : 0 ≤ E P := by rw [he]; split <;> simp
  let D := E + projectionPullback F K 1
  have hi := (projectionPullback_effective F K (by decide : 0 < 1)).1
  have hd : 0 ≤ D := add_nonneg (show 0 ≤ E from he0) hi
  refine ⟨D, hd, ?_⟩
  intro r hr P
  have hle := residual_le_pullback F K hr P
  rcases P with p | p
  · by_cases h : residualPlaceDivisor F K hr (.inl p) ≤ D (.inl p)
    · exact Or.inl h
    have hp := lt_of_le_of_lt (show 0 ≤ D (.inl p) from hd _) (lt_of_not_ge h)
    have hpb := pullback_of_residual_pos F K hr p hp
    rw [hpb] at hle
    have hout : (Sum.inl p : Place F K) ∉ S := by
      intro hmem
      apply h
      change _ ≤ E (.inl p) + projectionPullback F K 1 (.inl p)
      rw [he, ite_eq_left hmem]
      exact hle.trans (le_add_of_nonneg_right (hi _))
    unfold S at hout
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hout
    obtain ⟨hgood, hreg⟩ := hout
    obtain ⟨heq, hdvd⟩ := hreg p rfl
    rw [heq] at hle
    have hz := (projection_order_iff F K hr p 1).mpr (by rw [hpb, heq])
    refine Or.inr ⟨by omega, hgood, hz, ?_⟩
    intro hy
    rw [residualPlaceDivisor_inl_of_dvd F K hr p (hdvd r hz hy), heq] at hp
    simp at hp
  · left
    apply hle.trans
    change _ ≤ E (.inr p) + projectionPullback F K 1 (.inr p)
    rw [projectionPullback_inr, projectionPullback_inr]
    exact le_add_of_nonneg_left (he0 _)

end FormalDerivativeRiemann.GeneralFunctionField
