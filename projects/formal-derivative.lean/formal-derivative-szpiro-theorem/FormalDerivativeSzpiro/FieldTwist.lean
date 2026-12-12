import FormalDerivativeSzpiro.FieldProfile

/-! One global twist attains the optimal local orders outside a fixed
finite set for every non-special j in the number field. -/
namespace FormalDerivative.Szpiro.FieldProfile
open IsDedekindDomain HeightOneSpectrum NumberField WeierstrassCurve
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K]

theorem finite_nonunit {x : K} (hx : x ≠ 0) :
    {P : HeightOneSpectrum (𝓞 K) | P.valuation K x ≠ 1}.Finite := by
  refine ((Support.finite (𝓞 K) x).union (Support.finite (𝓞 K) x⁻¹)).subset ?_
  intro P hp
  by_contra h
  simp only [Set.mem_union, Support, Set.mem_ofPred_eq, not_or, not_lt] at h
  have hval := (Valuation.ne_zero_iff (P.valuation K)).mpr hx
  have hle := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ P.valuation K x from zero_le)
  rw [map_inv₀, mul_inv_cancel₀ hval, mul_one] at hle
  exact hp (le_antisymm h.1 hle)

theorem finite_flips {z : K} (hz : z ≠ 0) (hz' : z ≠ 1) :
    {P : HeightOneSpectrum (𝓞 K) | raw P z % 12 ≠ bestShift (raw P z)}.Finite := by
  have ht : base z ≠ 0 := div_ne_zero hz (sub_ne_zero.mpr hz')
  refine (finite_nonunit ht).subset ?_
  intro P hp he
  exact hp (by simp [raw, common, ord, he, bestShift])

omit [NumberField K] in
theorem twist_identity {z d : K} (hz : z ≠ 0) (hz' : z ≠ 1) (hd : d ≠ 0) :
    let u := d^2 * base z
    let v := d^3 * base z
    u ≠ 0 ∧ v ≠ 0 ∧ u^3-v^2 ≠ 0 ∧ u^3/(u^3-v^2) = z := by
  have h1 := sub_ne_zero.mpr hz'
  have ht : base z ≠ 0 := div_ne_zero hz h1
  have hu : d^2 * base z ≠ 0 := mul_ne_zero (pow_ne_zero _ hd) ht
  have hv : d^3 * base z ≠ 0 := mul_ne_zero (pow_ne_zero _ hd) ht
  dsimp only
  have he : (d^2 * base z)^3 = z * ((d^2 * base z)^3 - (d^3 * base z)^2) := by
    unfold base
    field_simp
    ring
  have hw : (d^2 * base z)^3 - (d^3 * base z)^2 ≠ 0 :=
    right_ne_zero_of_mul (he ▸ (pow_ne_zero 3 hu) :
      z * ((d^2 * base z)^3 - (d^3 * base z)^2) ≠ 0)
  exact ⟨hu,hv,hw,(div_eq_iff hw).mpr he⟩

theorem common_twist (P : HeightOneSpectrum (𝓞 K)) {z d : K}
    (ht : base z ≠ 0) (hd : d ≠ 0) :
    common P (d^2*base z) (d^3*base z) = raw P z + 6 * ord P d := by
  unfold raw common
  rw [ord_mul P (pow_ne_zero 2 hd) ht, ord_mul P (pow_ne_zero 3 hd) ht,
    ord_pow P hd, ord_pow P hd]
  norm_num only [Nat.cast_ofNat]
  omega

/-- The exceptional set precedes z. All places and slopes share one curve. -/
theorem simultaneous (K : Type*) [Field K] [NumberField K] :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ P : HeightOneSpectrum (𝓞 K), P ∉ S → P.valuation K 12 = 1) ∧
      ∀ z : K, z ≠ 0 → z ≠ 1 →
      ∃ (E : WeierstrassCurve K) (_ : E.IsElliptic), E.j / 1728 = z ∧
        ∀ P : HeightOneSpectrum (𝓞 K), P ∉ S →
          let s := bestShift (raw P z)
          RealizedAt P E (pole P z+s) (orderCharge (pole P z+s) s) := by
  obtain ⟨S,hS⟩ := numberField_twist_orders K
  let h12 := finite_nonunit (show (12 : K) ≠ 0 by norm_num)
  let F := S ∪ h12.toFinset
  have hgood (P : HeightOneSpectrum (𝓞 K)) (hp : P ∉ F) : P.valuation K 12 = 1 := by
    by_contra he
    exact hp (Finset.mem_union.mpr (.inr (h12.mem_toFinset.mpr he)))
  refine ⟨F,hgood,?_⟩
  intro z hz hz'
  have ht : base z ≠ 0 := div_ne_zero hz (sub_ne_zero.mpr hz')
  have hf := finite_flips hz hz'
  obtain ⟨d,hd,hdv⟩ := hS hf.toFinset
  let u := d^2 * base z
  let v := d^3 * base z
  obtain ⟨hu,hv,hw,hq⟩ := twist_identity hz hz' hd
  let E := mordellModel u v
  have hE : E.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, mordellModel_discriminant]
    exact mul_ne_zero (by norm_num) hw
  refine ⟨E,hE,?_,?_⟩
  · rw [j_eq, mordellModel_discriminant, mordellModel_c₄]
    change _ = z
    have hq' : u^3/(u^3-v^2) = z := hq
    have hw' : u^3-v^2 ≠ 0 := hw
    rw [← hq']
    field_simp
    ring
  · intro P hp
    have hp' : P ∉ S := fun h => hp (Finset.mem_union.mpr (.inl h))
    have he : ord P d = if raw P z % 12 = bestShift (raw P z) then 0 else 1 := by
      rw [ord, hdv P hp']
      simp only [hf.mem_toFinset, Set.mem_ofPred_eq, ne_eq, ite_not]
    have hs : common P u v % 12 = bestShift (raw P z) := by
      rw [common_twist P ht hd, he, bestShift_flip]
    have hr := short_orders_at P (hgood P hp) (u := u) (v := v) hu hv hw hq
    dsimp only at hr ⊢
    rw [hs] at hr
    exact hr

end FormalDerivative.Szpiro.FieldProfile
