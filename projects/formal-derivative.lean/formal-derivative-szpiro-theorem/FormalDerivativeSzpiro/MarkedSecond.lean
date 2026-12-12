import FormalDerivativeSzpiro.MarkedChord

/-! Keeping every contact except possibly its first layer forces a
height gap. The same second point must pay at all the places. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]

noncomputable def archLoss (t u : K) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) * lostLog t u v.val

def keepsLayers (t u : K) : Prop :=
  ∀ P : Place K, boundaryOrder P t - chordOrder P t u ≤
    if P.valuation K (-t) = 1 ∧ P.valuation K (1 - -t) = 1 then 0 else 1

theorem joint_terms {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    Function.HasFiniteSupport (fun P : Place K =>
      if P.valuation K (-t) = 1 ∧ P.valuation K (1 - -t) = 1 then (0 : ℝ) else weight P) := by
  have hn : 1 - -t ≠ 0 := by rwa [sub_neg_eq_add, add_comm]
  refine ((finite_nonunit (neg_ne_zero.mpr ht)).union (finite_nonunit hn)).subset ?_
  intro P hp
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hp (ite_eq_left h)

/-- The bound is pointwise, so archimedean loss cannot be hidden in
a constant that is allowed to depend on the configuration. -/
theorem second_height {t u : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (hu : u ≠ 0)
    (hne : t ≠ u) (h : keepsLayers t u) :
    2 * logHeight (affine t) ≤ logHeight (affine u) + archLoss t u + joint (-t) := by
  have hf : finiteTerms (lostLog t u) :=
    (boundary_terms ht hs).sub (chord_terms ht hu hne)
  have hb : (∑ᶠ P : Place K, lostLog t u (FinitePlace.mk P).val) ≤ joint (-t) := by
    refine finsum_le_finsum hf (joint_terms ht hs) fun P => ?_
    rw [lost_order P ht hs hu hne]
    have ho := h P
    split_ifs at ho ⊢
    · exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ho) (weight_nonneg P)
    · exact mul_le_of_le_one_left (weight_nonneg P) (by exact_mod_cast ho)
  have he := sum_lost ht hs hu hne
  unfold placeSum at he
  unfold archLoss
  linarith only [hb, he]

/-- Only a second point of small height *and* small archimedean
loss could yield the switch bound from one-layer matching. -/
theorem switch_of_second {δ B : ℝ} (h : ∀ t : K, t ≠ 0 → t+1 ≠ 0 →
    ∃ u : K, u ≠ 0 ∧ t ≠ u ∧ keepsLayers t u ∧
      logHeight (affine u) + archLoss t u ≤ (1+δ) * logHeight (affine t) + B) :
    SwitchBound K δ := by
  refine ⟨B, fun t ht hs r s => ?_⟩
  obtain ⟨u,hu,hne,hh,hcost⟩ := h t ht hs
  have hb := second_height ht hs hu hne hh
  have hmax := (score_joint ht hs).2 (show score t r s ∈
    {x : ℝ | ∃ r s, score t r s = x} from ⟨r,s,rfl⟩)
  rw [← logHeight_smul_eq_logHeight (jac t) (mul_ne_zero ht hs), ← scale_jac ht hs]
  linarith only [hb,hcost,hmax]

/-- This obstruction concerns every competing point for this particular
bad z, not just a prescribed family of rational maps. -/
theorem bad_second_cost {δ B : ℝ} {S : Set K} {z : K} (hz : badPoint δ B S z)
    {u : K} (hu : u ≠ 0) (hne : -z ≠ u) (h : keepsLayers (-z) u) :
    (1+δ) * markedHeight z + B < logHeight (affine u) + archLoss (-z) u := by
  obtain ⟨_,h0,h1,hb⟩ := hz
  have ht := neg_ne_zero.mpr h0
  have hs : -z+1 ≠ 0 := by rw [add_comm, ← sub_eq_add_neg]; exact sub_ne_zero.mpr h1.symm
  have hl := second_height ht hs hu hne h
  rw [neg_neg] at hl
  unfold frameExcess at hb
  unfold markedHeight
  linarith only [hl, hb, (frame_loss_window ht hs).2]

end FormalDerivative.Szpiro.FieldProfile.Line
