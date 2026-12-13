import FormalDerivativeRiemann.DedekindFrobGeneratorChannel

/-! Select one cyclic subgroup on an unmarked interval. Center the averaged
polynomial at the main term before testing the common threshold. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical NNReal
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1400000

section
variable {P : ℚ[X]}

noncomputable def generatorWindowPoly (g : P.Gal) (v : ℝ≥0) (b c T : ℝ) : ℝ[X] :=
  C ((sameGenerators g).card : ℝ)⁻¹ *
    (∑ h ∈ sameGenerators g, placeWindowPoly h v b c T) - C (b / Fintype.card P.Gal)

theorem generatorWindowPoly_degree (g : P.Gal) (v : ℝ≥0) (b c T : ℝ) :
    (generatorWindowPoly g v b c T).natDegree ≤ 2 * normalPolyOrder c T := by
  unfold generatorWindowPoly
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ (by simp)
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add]
  exact natDegree_sum_le_of_forall_le _ _ fun h _ => placeWindowPoly_degree h v b c T

theorem generatorWindowPoly_error (g : P.Gal) (v : ℝ≥0) (b c T Y R : ℝ)
    (h : ∀ t : P.Gal, |(∑ p ∈ logBandPrimes Y R, movingPlaceTerm t v b Y p) -
        (placeWindowPoly t v b c T).eval Y| ≤ 2 * Real.exp (-T)) :
    |generatorWindowExcess P g v b Y R - (generatorWindowPoly g v b c T).eval Y| ≤
      2 * Real.exp (-T) := by
  rw [generatorWindowExcess_eq, generatorWindowPoly, eval_sub, eval_mul, eval_C,
    eval_C, eval_finsetSum, inv_mul_eq_div]
  unfold placeWindowExcess
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ (sameGenerators_pos g).ne', sub_sub_sub_cancel_right,
    ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos (sameGenerators_pos g),
    div_le_iff₀ (sameGenerators_pos g)]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _t ∈ sameGenerators g, 2 * Real.exp (-T) := sum_le_sum fun t _ => h t
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

end

variable {K : Type*} [Field K] [NumberField K]

theorem channelExcess_generator_witness (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    (m : Bool) (v : ℝ≥0) (b Y R : ℝ)
    (hl : ∀ p ∈ logBandPrimes Y R, frobThreshold θ < p)
    {a : ℝ} (ha : 0 ≤ a)
    (h : (Module.finrank ℚ K : ℝ) * Fintype.card (minpoly ℚ (θ:K)).Gal * a <
      channelExcess K m v b Y R) :
    ∃ g : (minpoly ℚ (θ:K)).Gal, a < generatorWindowExcess (minpoly ℚ (θ:K)) g v b Y R := by
  rw [channelExcess_generator_reconstruct θ he hd m v b Y R hl] at h
  by_contra! hf
  apply h.not_ge
  have hi := minpoly.irreducible (IsIntegral.of_finite ℚ (θ:K))
  refine (Finset.sum_le_sum (fun g _ => mul_le_mul_of_nonneg_left (hf g)
    (Nat.cast_nonneg (channelMultiplicity (minpoly ℚ (θ:K)) m g)))).trans ?_
  rw [← Finset.sum_mul,channelMultiplicity_sum hi m,hd]
  apply mul_le_mul_of_nonneg_right _ ha
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  split
  · exact sub_le_self _ zero_le_one
  · exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)

theorem generatorWindow_marked_selection (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    {r b : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) (hb : 0 ≤ b) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop,
    ∀ (v : ℝ≥0) (ε : ℝ), (v:ℝ) = c*T → 0 ≤ ε →
    ∃ M : Finset ℝ, (M.card:ℝ) ≤ B*T ∧
    ∀ l u : ℝ, T/2 ≤ l → l ≤ u → u ≤ 3*T/2 → (∀ x ∈ Set.Icc l u, x ∉ M) →
    ∀ m : Bool, (Module.finrank ℚ K : ℝ) * Fintype.card (minpoly ℚ (θ:K)).Gal *
      (ε + 4*Real.exp (-T)) < channelExcess K m v b l (r*T) →
    ∃ g : (minpoly ℚ (θ:K)).Gal, ∀ Y ∈ Set.Icc l u, ∀ R ∈ Set.Icc (r*T) (T/4),
      ε < generatorWindowExcess (minpoly ℚ (θ:K)) g v b Y R := by
  let P := minpoly ℚ (θ:K)
  obtain ⟨c₀,hc₀,hpoly⟩ := placeWindowPoly_moving_error (L := P.SplittingField) hr hb
  refine ⟨c₀,hc₀,?_⟩
  intro c hc hcc
  obtain ⟨D,hD,hdeg⟩ := normalPolyOrder_linear hc
  have hG : 0 < (Fintype.card P.Gal : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨(Fintype.card P.Gal : ℝ)*D,mul_pos hG hD,?_⟩
  filter_upwards [hpoly c hc hcc,logBand_large (frobThreshold θ),eventually_ge_atTop 1]
    with T hp hlarge hT
  intro v ε hv hε
  let f := fun g : P.Gal => generatorWindowPoly g v b c T
  let q := ε + 2*Real.exp (-T)
  refine ⟨thresholdMarks f q,?_,?_⟩
  · have hm := thresholdMarks_card f q (fun g => generatorWindowPoly_degree g v b c T)
    rw [mul_assoc]
    have hcast : ((thresholdMarks f q).card : ℝ) ≤
        (Fintype.card P.Gal : ℝ) * (2*(normalPolyOrder c T:ℝ)) := by exact_mod_cast hm
    exact hcast.trans (mul_le_mul_of_nonneg_left (hdeg T hT) hG.le)
  intro l u hl hlu hu hclear m hm
  have hrT : r*T ≤ T/4 := by linarith only [mul_le_mul_of_nonneg_right hr' (zero_le_one.trans hT)]
  obtain ⟨g,hg⟩ := channelExcess_generator_witness θ he hd m v b l (r*T) (hlarge l _ hl hrT)
    (by positivity : 0 ≤ ε + 4*Real.exp (-T)) hm
  have hstart : q < (f g).eval l := by
    have hh := generatorWindowPoly_error (P := P) g v b c T l (r*T)
      (fun h => hp h v l (r*T) hv ⟨hl,hlu.trans hu⟩ ⟨le_rfl,hrT⟩)
    unfold q f P
    linarith only [hg,(abs_le.mp hh).2]
  refine ⟨g,?_⟩
  intro Y hY R hR
  have hval := thresholdMarks_persist hclear hstart Y hY
  have hh := generatorWindowPoly_error (P := P) g v b c T Y R
    (fun h => hp h v Y R hv ⟨hl.trans hY.1,hY.2.trans hu⟩ hR)
  unfold q f P at hval
  linarith only [hval,(abs_le.mp hh).1]

end FormalDerivativeRiemann.Dedekind
