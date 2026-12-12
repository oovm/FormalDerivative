import FormalDerivativeSzpiro.MarkedHeight

/-! A fixed-field, unnormalized three-point inequality suffices for all
slopes above six. The three-point inequality remains a hypothesis. -/
namespace FormalDerivative.Szpiro.FieldProfile
open NumberField
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K]
open Height

noncomputable def truncated (a : Fin 3 → K) : ℝ :=
  ∑ᶠ P : Place K, if ∀ i j, P.valuation K (a i) = P.valuation K (a j)
    then 0 else weight P

def ThreePointBound (K : Type*) [Field K] [NumberField K] (η : ℝ) : Prop :=
  ∃ B : ℝ, ∀ a : Fin 3 → K, ∑ i, a i = 0 → (∀ i, a i ≠ 0) →
    logHeight a ≤ (1+η) * truncated a + B

namespace Pair
variable (x : Pair K)

omit [NumberField K] in
theorem triple_spec : ∑ i, x.triple i = 0 ∧ ∀ i, x.triple i ≠ 0 := by
  constructor
  · rw [Fin.sum_univ_three]
    change x.u^3 + -(x.v^2) + -(x.u^3-x.v^2) = 0
    ring
  · intro i
    fin_cases i
    · exact pow_ne_zero 3 x.hu
    · exact neg_ne_zero.mpr (pow_ne_zero 2 x.hv)
    · exact neg_ne_zero.mpr x.hw

theorem triple_truncated : truncated x.triple = x.contacts := by
  unfold truncated contacts
  refine finsum_congr fun P => ?_
  have he : (∀ i j, P.valuation K (x.triple i) = P.valuation K (x.triple j)) ↔
      3*ord P x.u = 2*ord P x.v ∧ 3*ord P x.u = ord P (x.u^3-x.v^2) := by
    have ha : P.valuation K (x.triple 0) = WithZero.exp (-(3*ord P x.u)) := by
      change P.valuation K (x.u^3) = _
      rw [ord_spec P (pow_ne_zero 3 x.hu),ord_pow P x.hu,Nat.cast_ofNat]
    have hb : P.valuation K (x.triple 1) = WithZero.exp (-(2*ord P x.v)) := by
      change P.valuation K (-(x.v^2)) = _
      rw [Valuation.map_neg,ord_spec P (pow_ne_zero 2 x.hv),ord_pow P x.hv,Nat.cast_ofNat]
    have hc : P.valuation K (x.triple 2) = WithZero.exp (-ord P (x.u^3-x.v^2)) := by
      change P.valuation K (-(x.u^3-x.v^2)) = _
      rw [Valuation.map_neg,ord_spec P x.hw]
    constructor
    · intro h
      simpa only [ha,hb,hc,WithZero.exp_inj,neg_inj] using And.intro (h 0 1) (h 0 2)
    · rintro ⟨hab,hac⟩
      have h (i : Fin 3) : P.valuation K (x.triple i) = P.valuation K (x.triple 0) := by
        fin_cases i
        · rfl
        · exact hb.trans (by rw [ha,hab])
        · exact hc.trans (by rw [ha,hac])
      exact fun i j => (h i).trans (h j).symm
  simp only [contact,he]

theorem marked_defect {L : ℝ} (hL : 6 ≤ L) :
    x.excess L + L * truncated x.triple ≤ (1+5*L/6) * logHeight x.triple := by
  obtain ⟨ha,hb,hc⟩ := x.total_le_height
  rw [x.triple_truncated]
  exact x.marked_height hL ha hb hc

end Pair

theorem curves_of_three_points {L : ℝ} (hL : 6 < L)
    (h : ThreePointBound K ((L-6)/(6+5*L))) : CurveBound K L := by
  obtain ⟨B,h⟩ := h
  apply curves_of_sixth hL.le
  apply sixth_of_marked hL (B := B)
  intro x
  obtain ⟨ha,hb,hc⟩ := x.total_le_height
  refine ⟨_,ha,hb,hc,?_⟩
  rw [← x.triple_truncated]
  exact h x.triple x.triple_spec.1 x.triple_spec.2

theorem all_curves_of_three_points (h : ∀ η : ℝ, 0 < η → ThreePointBound K η) :
    ∀ L : ℝ, 6 < L → CurveBound K L :=
  fun L hL => curves_of_three_points hL (h _ (div_pos (by linarith) (by linarith)))

end FormalDerivative.Szpiro.FieldProfile
