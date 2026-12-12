import FormalDerivativeSzpiro.FieldExcess

/-! The same fixed exceptional set works in both directions over a number
field. The restriction z ≠ 0, 1 applies only to the scalar side. -/
namespace FormalDerivative.Szpiro.FieldProfile
open NumberField WeierstrassCurve
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K]

noncomputable def curveSum (L : ℝ) (E : WeierstrassCurve K) : ℝ := ∑ᶠ P, actual L E P
noncomputable def profileSum (L : ℝ) (z : K) : ℝ := ∑ᶠ P, target L z P
noncomputable def errorSum (L : ℝ) (S : Finset (Place K)) : ℝ := ∑ᶠ P, cost L S P

theorem actual_finite (L : ℝ) (E : WeierstrassCurve K) [E.IsElliptic] :
    Function.HasFiniteSupport (actual L E) := by
  refine (finite_bad_places (A := 𝓞 K) E).subset ?_
  intro P hp
  change minDiscOrd P E ≠ 0
  intro hd
  exact hp (by simp [actual, hd, (condExp_eq_zero_iff P E).mpr hd])

theorem target_finite (L : ℝ) {z : K} (hz : z ≠ 0) (hz' : z ≠ 1) :
    Function.HasFiniteSupport (target L z) := by
  have ht : base z ≠ 0 := div_ne_zero hz (sub_ne_zero.mpr hz')
  refine ((finite_nonunit hz).union (finite_nonunit ht)).subset ?_
  intro P hp
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq, not_or, not_not] at h
  exact hp (by simp [target, pole, bestShift, raw, common, ord, h.1, h.2, orderCharge])

theorem cost_support (L : ℝ) (S : Finset (Place K)) :
    Function.support (cost L S) ⊆ ↑S := by
  intro P hp
  by_contra h
  exact hp (by simp [cost, show P ∉ S from h])

theorem errorSum_eq (L : ℝ) (S : Finset (Place K)) :
    errorSum L S = ∑ P ∈ S, (3 * (ord P 12 : ℝ) + 11 + 2*L) * weight P := by
  rw [errorSum, finsum_eq_sum_of_support_subset _ (cost_support L S)]
  exact Finset.sum_congr rfl fun P hp => by rw [cost, ite_eq_left hp]

theorem curve_le (S : Finset (Place K)) (hS : ∀ P : Place K, P ∉ S → P.valuation K 12 = 1)
    {z : K} (hz : z ≠ 0) (hz' : z ≠ 1)
    (E : WeierstrassCurve K) [E.IsElliptic] (he : E.j / 1728 = z)
    {L : ℝ} (hL : 6 ≤ L) : curveSum L E ≤ profileSum L z + errorSum L S := by
  have hc := S.finite_toSet.subset (cost_support L S)
  have ht := target_finite L hz hz'
  rw [curveSum, profileSum, errorSum, ← finsum_add_distrib ht hc]
  apply finsum_le_finsum (actual_finite L E) (ht.add hc)
  intro P
  by_cases hp : P ∈ S
  · exact (exceptional_compare S P hp hz hz' E he hL).1
  · rw [Pi.add_apply, cost, ite_eq_right hp, add_zero]
    exact regular_le P (hS P hp) hz hz' E he hL

theorem profile_le (S : Finset (Place K)) {z : K} (hz : z ≠ 0) (hz' : z ≠ 1)
    (E : WeierstrassCurve K) [E.IsElliptic] (he : E.j / 1728 = z)
    (hopt : ∀ P : Place K, P ∉ S →
      let s := bestShift (raw P z)
      RealizedAt P E (pole P z+s) (orderCharge (pole P z+s) s))
    {L : ℝ} (hL : 6 ≤ L) : profileSum L z ≤ curveSum L E + errorSum L S := by
  have hc := S.finite_toSet.subset (cost_support L S)
  have ha := actual_finite L E
  rw [curveSum, profileSum, errorSum, ← finsum_add_distrib ha hc]
  apply finsum_le_finsum (target_finite L hz hz') (ha.add hc)
  intro P
  by_cases hp : P ∈ S
  · exact (exceptional_compare S P hp hz hz' E he hL).2
  · obtain ⟨hd,hf⟩ := (hopt P hp).local_data
    rw [Pi.add_apply, cost, ite_eq_right hp, add_zero, target]
    dsimp only
    rw [hf, hd, Int.cast_natCast, Int.cast_natCast]
    exact le_rfl

theorem special_bound (S : Finset (Place K)) (hS : ∀ P : Place K, P ∉ S → P.valuation K 12 = 1)
    (E : WeierstrassCurve K) [E.IsElliptic] (he : E.j / 1728 = 0 ∨ E.j / 1728 = 1)
    {L : ℝ} (hL : 6 ≤ L) : curveSum L E ≤ errorSum L S :=
  finsum_le_finsum (actual_finite L E) (S.finite_toSet.subset (cost_support L S))
    (special_le S hS E he hL)

/-- Uniform boundedness, not a proof of the bound. -/
theorem field_tame_iff_profile (K : Type*) [Field K] [NumberField K] (L : ℝ) (hL : 6 ≤ L) :
    (∃ B : ℝ, ∀ (E : WeierstrassCurve K) [E.IsElliptic], curveSum L E ≤ B) ↔
      (∃ B : ℝ, ∀ z : K, z ≠ 0 → z ≠ 1 → profileSum L z ≤ B) := by
  obtain ⟨S,hS,hall⟩ := simultaneous K
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B + errorSum L S, ?_⟩
    intro z hz hz'
    obtain ⟨E,hE,he,hopt⟩ := hall z hz hz'
    exact (profile_le S hz hz' E he hopt hL).trans (add_le_add_left (hB E) _)
  · rintro ⟨B,hB⟩
    refine ⟨max (errorSum L S) (B + errorSum L S), ?_⟩
    intro E hE
    by_cases hj : E.j / 1728 = 0 ∨ E.j / 1728 = 1
    · exact (special_bound S hS E hj hL).trans (le_max_left _ _)
    · push Not at hj
      exact (curve_le S hS hj.1 hj.2 E rfl hL).trans
        ((add_le_add_left (hB _ hj.1 hj.2) _).trans (le_max_right _ _))

end FormalDerivative.Szpiro.FieldProfile
