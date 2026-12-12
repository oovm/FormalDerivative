import FormalDerivativeSzpiro.MarkedOrders

/-! Sum the marked inequality before making any height estimate. -/
namespace FormalDerivative.Szpiro.FieldProfile
open NumberField
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K]

namespace Pair
variable (x : Pair K)

noncomputable def contacts : ℝ := ∑ᶠ P, x.contact P

noncomputable def total (y : K) : ℝ := ∑ᶠ P, x.mass y P

theorem contact_finite : Function.HasFiniteSupport x.contact := by
  refine (((finite_nonunit x.hu).union (finite_nonunit x.hv)).union
    (finite_nonunit x.hw)).subset ?_
  intro P hp
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq, not_or, not_not] at h
  exact hp (by simp [contact, ord, h.1.1, h.1.2, h.2])

theorem mass_finite {y : K} (hy : y ≠ 0) : Function.HasFiniteSupport (x.mass y) := by
  refine (((finite_nonunit x.hu).union (finite_nonunit x.hv)).union
    (finite_nonunit hy)).subset ?_
  intro P hp
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq, not_or, not_not] at h
  exact hp (by simp [mass, common, ord, h.1.1, h.1.2, h.2])

private theorem scale {f : Place K → ℝ} (hf : Function.HasFiniteSupport f) (r : ℝ) :
    Function.HasFiniteSupport (fun P => r * f P) :=
  hf.subset fun P hp h => hp (by change r * f P = 0; rw [show f P = 0 from h,mul_zero])

theorem marked_sum {L : ℝ} (hL : 6 ≤ L) :
    x.excess L + L * x.contacts ≤
      x.total (x.u^3-x.v^2) + L/3 * x.total (x.u^3) + L/2 * x.total (x.v^2) := by
  have ht := scale x.contact_finite L
  have hw := x.mass_finite x.hw
  have ha := scale (x.mass_finite (pow_ne_zero 3 x.hu)) (L/3)
  have hb := scale (x.mass_finite (pow_ne_zero 2 x.hv)) (L/2)
  have hwa : Function.HasFiniteSupport
      (fun P => x.mass (x.u^3-x.v^2) P + L/3 * x.mass (x.u^3) P) := hw.add ha
  rw [excess,contacts,total,total,total,mul_finsum,mul_finsum,mul_finsum,
    ← finsum_add_distrib (x.term_finite L) ht,← finsum_add_distrib hw ha,
    ← finsum_add_distrib hwa hb]
  exact finsum_le_finsum ((x.term_finite L).add ht) ((hw.add ha).add hb)
    fun P => x.marked_local P hL

theorem marked_height {L H : ℝ} (hL : 6 ≤ L)
    (ha : x.total (x.u^3) ≤ H) (hb : x.total (x.v^2) ≤ H)
    (hc : x.total (x.u^3-x.v^2) ≤ H) :
    x.excess L + L * x.contacts ≤ (1 + 5*L/6) * H := by
  have h₀ : 0 ≤ L := by linarith
  exact (x.marked_sum hL).trans (by
    linarith [mul_le_mul_of_nonneg_left ha h₀, mul_le_mul_of_nonneg_left hb h₀])

end Pair

/-- Only the three finite multiplicity sums are needed. No height
estimate or external theorem is built into the definition of a pair. -/
theorem sixth_of_marked {L : ℝ} (hL : 6 < L) {B : ℝ}
    (h : ∀ x : Pair K, ∃ H : ℝ, x.total (x.u^3) ≤ H ∧ x.total (x.v^2) ≤ H ∧
      x.total (x.u^3-x.v^2) ≤ H ∧ H ≤ (1 + (L-6)/(6+5*L)) * x.contacts + B) :
    SixthBound K L := by
  have hd : 0 < 6 + 5*L := by linarith
  have he : (1 + 5*L/6) * (1 + (L-6)/(6+5*L)) = L := by field_simp; ring
  refine ⟨Real.exp ((1+5*L/6)*B),Real.exp_pos _,fun x => ?_⟩
  apply (x.excess_le_iff L (Real.exp_pos _)).mp
  rw [Real.log_exp]
  obtain ⟨H,ha,hb,hc,hh⟩ := h x
  have hh' := (x.marked_height hL.le ha hb hc).trans
    (mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+5*L/6 by linarith))
  rw [mul_add,← mul_assoc,he] at hh'
  linarith

end FormalDerivative.Szpiro.FieldProfile
