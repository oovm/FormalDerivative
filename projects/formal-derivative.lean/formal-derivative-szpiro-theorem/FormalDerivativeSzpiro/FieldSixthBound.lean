import FormalDerivativeSzpiro.FieldSixthNorm

/-! For every fixed number field, bounding all curves is equivalent to
bounding the normalized Mordell difference by its reduced support. -/
namespace FormalDerivative.Szpiro.FieldProfile
open NumberField WeierstrassCurve
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Pair

omit [NumberField K] in
theorem ratio_ne (x : Pair K) :
    x.u^3/(x.u^3-x.v^2) ≠ 0 ∧ x.u^3/(x.u^3-x.v^2) ≠ 1 := by
  refine ⟨div_ne_zero (pow_ne_zero _ x.hu) x.hw,?_⟩
  intro h
  have he := (div_eq_one_iff_eq x.hw).mp h
  exact pow_ne_zero 2 x.hv (by linear_combination he)

omit [NumberField K] in
theorem of_ratio {z : K} (hz : z ≠ 0) (hz' : z ≠ 1) :
    ∃ x : Pair K, x.u^3/(x.u^3-x.v^2) = z := by
  obtain ⟨hu,hv,hw,hq⟩ := twist_identity hz hz' (one_ne_zero : (1:K) ≠ 0)
  exact ⟨⟨_,_,hu,hv,hw⟩,hq⟩

theorem compare (x : Pair K) {z : K} (hz : x.u^3/(x.u^3-x.v^2) = z)
    {L : ℝ} (hL : 6 ≤ L) :
    x.excess (2*L-6) ≤ profileSum L z ∧ profileSum L z ≤ x.excess L := by
  obtain ⟨h₀,h₁⟩ := x.ratio_ne
  rw [hz] at h₀ h₁
  have ht := target_finite L h₀ h₁
  exact ⟨finsum_le_finsum (x.term_finite _) ht
    (fun P => (sixth_compare P x.hu x.hv x.hw hz hL).1),
    finsum_le_finsum ht (x.term_finite _)
    (fun P => (sixth_compare P x.hu x.hv x.hw hz hL).2)⟩

theorem critical_eq (x : Pair K) :
    x.excess 6 = profileSum 6 (x.u^3/(x.u^3-x.v^2)) := by
  have h := x.compare rfl (le_refl (6:ℝ))
  rw [show (2:ℝ)*6-6 = 6 by norm_num] at h
  exact le_antisymm h.1 h.2

end Pair

def SixthBound (K : Type*) [Field K] [NumberField K] (L : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : Pair K, (Ideal.absNorm x.differenceIdeal : ℝ) ≤
    C * (Ideal.absNorm x.radicalIdeal : ℝ)^L

def CurveBound (K : Type*) [Field K] [NumberField K] (L : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (E : WeierstrassCurve K) [E.IsElliptic],
    (Ideal.absNorm (discIdeal E) : ℝ) ≤ C * (Ideal.absNorm (tameIdeal E) : ℝ)^L

theorem curves_of_sixth {L : ℝ} (hL : 6 ≤ L) (h : SixthBound K L) : CurveBound K L := by
  obtain ⟨C,hC,h⟩ := h
  apply (field_norm_iff_profile K L hL).mpr
  refine ⟨Real.log C,?_⟩
  intro z hz hz'
  obtain ⟨x,hx⟩ := Pair.of_ratio hz hz'
  exact (x.compare hx hL).2.trans ((x.excess_le_iff L hC).mpr (h x))

theorem sixth_of_curves {L : ℝ} (hL : 6 ≤ L) (h : CurveBound K L) :
    SixthBound K (2*L-6) := by
  obtain ⟨B,hB⟩ := (field_norm_iff_profile K L hL).mp h
  refine ⟨Real.exp B,Real.exp_pos B,?_⟩
  intro x
  apply (x.excess_le_iff _ (Real.exp_pos B)).mp
  rw [Real.log_exp]
  exact (x.compare rfl hL).1.trans (hB _ x.ratio_ne.1 x.ratio_ne.2)

theorem field_sixth_iff (K : Type*) [Field K] [NumberField K] :
    (∀ L : ℝ, 6 < L → CurveBound K L) ↔ (∀ L : ℝ, 6 < L → SixthBound K L) := by
  constructor
  · intro h L hL
    have hm : 6 < (L+6)/2 := by linarith
    have hs := sixth_of_curves hm.le (h _ hm)
    rwa [show 2*((L+6)/2)-6 = L by ring] at hs
  · exact fun h L hL => curves_of_sixth hL.le (h L hL)

theorem field_sixth_endpoint_iff (K : Type*) [Field K] [NumberField K] :
    CurveBound K 6 ↔ SixthBound K 6 := by
  refine ⟨fun h => ?_, curves_of_sixth le_rfl⟩
  have hs := sixth_of_curves le_rfl h
  rwa [show (2:ℝ)*6-6 = 6 by norm_num] at hs

end FormalDerivative.Szpiro.FieldProfile
