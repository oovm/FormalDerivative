import FormalDerivativeSzpiro.LocalModel

/-! The two-chart divisors realized on local minimal models of one curve. -/
namespace FormalDerivative.Szpiro

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WeierstrassCurve
open scoped WithZero Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

section Local

variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K]
  [Algebra A K] [IsFractionRing A K]

/-- Both integers refer to the same minimal equation in the given orbit. -/
def RealizedAt (P : IsDedekindDomain.HeightOneSpectrum A) (W : WeierstrassCurve K)
    (d f : ℤ) : Prop :=
  let S := (P.valuation K).valuationSubring
  ∃ C : VariableChange K, let E := C • W
    E.IsMinimal S ∧ P.valuation K E.Δ = WithZero.exp (-d) ∧
    (f = 0 ↔ E.HasGoodReduction S) ∧ (f = 1 ↔ E.HasMultiplicativeReduction S) ∧
    (f = 2 ↔ E.HasAdditiveReduction S)

private theorem twelve_unit (P : IsDedekindDomain.HeightOneSpectrum A)
    (h : IsUnit (12 : A)) : P.valuation K 12 = 1 := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
  have hl := valuation_le_one (K := K) P 12
  have hr := valuation_le_one (K := K) P y
  have hm := congrArg (fun z => P.valuation K (algebraMap A K z)) hy
  simp only [map_mul, map_one, map_ofNat] at hm hl
  exact le_antisymm hl (hm.symm.le.trans (mul_le_of_le_one_right zero_le hr))

theorem minimal_at_place_of_unit (P : IsDedekindDomain.HeightOneSpectrum A)
    (h12 : P.valuation K 12 = 1) {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (he : u^3 - v^2 = w) :
    let ord := fun x => -WithZero.log (P.valuation K x)
    let m := min (3 * ord u) (2 * ord v)
    let d := ord w - 12*(m/12)
    RealizedAt P (mordellModel u v) d (orderCharge d (m - 12*(m/12))) := by
  let S := (P.valuation K).valuationSubring
  have ho (x : K) (hx : x ≠ 0) : valuation K (maximalIdeal S) x =
      WithZero.exp (- -WithZero.log (P.valuation K x)) := by
    rw [place_dvr_valuation, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)]
  have hh := local_model_of_orders S (u := u) (v := v)
    (by rw [place_dvr_valuation]; exact h12)
    (ho u hu) (ho v hv) (by rw [he]; exact ho w hw : valuation K (maximalIdeal S)
      (u^3-v^2) = WithZero.exp (- -WithZero.log (P.valuation K w)))
  obtain ⟨C, hC, hd, hf⟩ := hh
  rw [place_dvr_valuation] at hd
  exact ⟨C, hC, hd, hf⟩

theorem minimal_at_place (P : IsDedekindDomain.HeightOneSpectrum A)
    (h12 : IsUnit (12 : A)) {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (he : u^3 - v^2 = w) :
    let ord := fun x => -WithZero.log (P.valuation K x)
    let m := min (3 * ord u) (2 * ord v)
    let d := ord w - 12*(m/12)
    RealizedAt P (mordellModel u v) d (orderCharge d (m - 12*(m/12))) :=
  minimal_at_place_of_unit P (twelve_unit P h12) hu hv hw he

private theorem twelve_in_chart (F A : Type*) [Field F] [CommRing A] [Algebra F A]
    (h : (12 : F) ≠ 0) : IsUnit (12 : A) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h).map (algebraMap F A)

/-- Minimality in both directions forces a unit change of scale. -/
private theorem minimal_values (S : Type*) [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]
    (E : WeierstrassCurve L) (C : VariableChange L) (hm : E.IsMinimal S)
    (hn : (C • E).IsMinimal S) (hne : E.Δ ≠ 0) :
    let V := valuation L (maximalIdeal S)
    V (C • E).Δ = V E.Δ ∧ V (C • E).c₄ = V E.c₄ := by
  let V := valuation L (maximalIdeal S)
  have haux : valuation_Δ_aux S (C • E) = valuation_Δ_aux S E := by
    rcases le_total (valuation_Δ_aux S (C • E)) (valuation_Δ_aux S E) with h | h
    · refine le_antisymm h ?_
      have hi : (C⁻¹ • C • E).IsIntegral S := by rw [inv_smul_smul]; infer_instance
      have hn' := hn.val_Δ_maximal.2 hi
      simp only [inv_smul_smul, one_smul] at hn'
      exact hn' h
    · refine le_antisymm ?_ h
      have hi : (C • E).IsIntegral S := inferInstance
      have hm' := hm.val_Δ_maximal.2 hi
      simp only [one_smul] at hm'
      exact hm' h
  have hd : V (C • E).Δ = V E.Δ := by
    have hh := congrArg Subtype.val haux
    rwa [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at hh
  refine ⟨hd, ?_⟩
  rw [variableChange_Δ, map_mul, map_pow] at hd
  have hu : V (↑C.u⁻¹ : L) ^ 12 = 1 :=
    mul_right_cancel₀ ((Valuation.ne_zero_iff V).mpr hne) (hd.trans (one_mul _).symm)
  have hc : V (↑C.u⁻¹ : L) = 1 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · exact (pow_lt_one₀ zero_le h (by decide : (12 : ℕ) ≠ 0)).ne hu
    · exact (one_lt_pow₀ h (by decide : (12 : ℕ) ≠ 0)).ne hu.symm
  change V (C • E).c₄ = V E.c₄
  rw [variableChange_c₄, map_mul, map_pow, hc, one_pow, one_mul]

theorem RealizedAt.unique {P : IsDedekindDomain.HeightOneSpectrum A}
    {W : WeierstrassCurve K} {d f d' f' : ℤ}
    (h : RealizedAt P W d f) (h' : RealizedAt P W d' f') : d = d' ∧ f = f' := by
  obtain ⟨C, hm, hd, h0, h1, h2⟩ := h
  obtain ⟨B, hn, he, k0, k1, k2⟩ := h'
  let S := (P.valuation K).valuationSubring
  have hid : (B * C⁻¹) • C • W = B • W := by rw [mul_smul, inv_smul_smul]
  have hne : (C • W).Δ ≠ 0 :=
    (Valuation.ne_zero_iff (P.valuation K)).mp (hd ▸ WithZero.exp_ne_zero)
  have hh := minimal_values S (C • W) (B * C⁻¹) hm (by rw [hid]; exact hn) hne
  dsimp only at hh
  rw [hid] at hh
  obtain ⟨heq, hc⟩ := hh
  constructor
  · have hd' := heq
    rw [place_dvr_valuation, place_dvr_valuation, hd, he] at hd'
    simpa using congrArg WithZero.log hd'.symm
  · have hh := hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
      (W := C • W) S
    rw [hasGoodReduction_iff, hasMultiplicativeReduction_iff, hasAdditiveReduction_iff] at hh
    rw [hasGoodReduction_iff] at h0 k0
    rw [hasMultiplicativeReduction_iff] at h1 k1
    rw [hasAdditiveReduction_iff] at h2 k2
    rw [heq] at k0
    rw [heq, hc] at k1 k2
    simp only [hm, hn, true_and] at h0 h1 h2 k0 k1 k2
    rcases hh with h | h | h
    · exact (h0.mpr h.2).trans (k0.mpr h.2).symm
    · exact (h1.mpr h.2).trans (k1.mpr h.2).symm
    · exact (h2.mpr h.2).trans (k2.mpr h.2).symm

end Local

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- The inverse chart contributes only above the origin of the inverse parameter. -/
def RealizesDivisors (W : WeierstrassCurve K) (d f : Place F K →₀ ℤ) : Prop :=
  (∀ P : FinitePlace F K, RealizedAt P W (d (.inl P)) (f (.inl P))) ∧
  (∀ P : InfinityPlace F K,
    (P.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K) →
      RealizedAt P W (d (.inr P)) (f (.inr P))) ∧
    (P.asIdeal ∉ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K) →
      d (.inr P) = 0 ∧ f (.inr P) = 0))

variable {u v w : K}

theorem short_realizes_divisors (h12 : (12 : F) ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (he : u^3 - v^2 = w) :
    RealizesDivisors F K (mordellModel u v)
      (shortDiscriminant F K u v w) (shortBadDivisor F K u v w) := by
  classical
  have hlocal (P : Place F K) :
      let ord := fun x => trueDivisorFinsupp F K x P
      let m := min (3 * ord u) (2 * ord v)
      let d := ord w - 12*(m/12)
      shortDiscriminant F K u v w P = d ∧
        shortBadDivisor F K u v w P = orderCharge d (m - 12*(m/12)) := by
    simp only [shortBadDivisor, Finsupp.add_apply, divisorRadical_apply, shortDiscriminant,
      shortCommon, modelScale, Finsupp.mapRange_apply, Finsupp.sub_apply,
      Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, mordellMin_apply F K hu hv hw he,
      orderCharge, and_self]
  constructor
  · intro P
    obtain ⟨hd, hf⟩ := hlocal (.inl P)
    rw [hd, hf]
    simp only [trueDivisorFinsupp_inl, principalDivisor_eq_placeOrder F K P hu,
      principalDivisor_eq_placeOrder F K P hv, principalDivisor_eq_placeOrder F K P hw]
    exact minimal_at_place P (twelve_in_chart F _ h12) hu hv hw he
  · intro P
    obtain ⟨hd, hf⟩ := hlocal (.inr P)
    rw [hd, hf]
    constructor
    · intro hP
      simp only [trueDivisorFinsupp_inr, infinityPartFinsupp_apply, ite_eq_left hP,
        infinityPrincipalDivisor_eq_infinityOrder F K P hu,
        infinityPrincipalDivisor_eq_infinityOrder F K P hv,
        infinityPrincipalDivisor_eq_infinityOrder F K P hw]
      exact minimal_at_place P (twelve_in_chart F _ h12) hu hv hw he
    · intro hP
      simp [infinityPartFinsupp_apply, hP, orderCharge]

theorem RealizesDivisors.unique {W : WeierstrassCurve K}
    {d f d' f' : Place F K →₀ ℤ}
    (h : RealizesDivisors F K W d f) (h' : RealizesDivisors F K W d' f') :
    d = d' ∧ f = f' := by
  have hp (P : Place F K) : d P = d' P ∧ f P = f' P := by
    cases P with
    | inl P => exact (h.1 P).unique (h'.1 P)
    | inr P =>
      by_cases hP : P.asIdeal ∈
          (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
      · exact ((h.2 P).1 hP).unique ((h'.2 P).1 hP)
      · obtain ⟨hd, hf⟩ := (h.2 P).2 hP
        obtain ⟨hd', hf'⟩ := (h'.2 P).2 hP
        exact ⟨hd.trans hd'.symm, hf.trans hf'.symm⟩
  exact ⟨Finsupp.ext fun P => (hp P).1, Finsupp.ext fun P => (hp P).2⟩

/-- Existence and a bound for *any* choice of local minimal equations. -/
theorem reduction_sixfold (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (h12 : (12 : F) ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (he : u^3 - v^2 = w) (hW : w * D (u^3) - u^3 * D w ≠ 0) :
    (∃ d f, RealizesDivisors F K (mordellModel u v) d f) ∧
    ∀ d f, RealizesDivisors F K (mordellModel u v) d f →
      fullDivisorDegree F K d ≤
        6 * (fullDivisorDegree F K f + 2 * twoChartArithmeticGenus F K - 2) := by
  have h := short_realizes_divisors F K h12 hu hv hw he
  refine ⟨⟨_, _, h⟩, ?_⟩
  intro d f hdf
  obtain ⟨rfl, rfl⟩ := RealizesDivisors.unique F K hdf h
  exact short_model_sixfold F K D hD hDmap hu hv hw he hW

end FormalDerivative.Szpiro
