import FormalDerivativeSzpiro.MarkedAdelic

/-! Switching to a smaller logarithmic derivative cannot improve the
net contribution: one discrete step already pays the entire penalty. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]
variable [NumberField K]

theorem finite_log_eq (P : Place K) {y : K} (hy : y ≠ 0) :
    Real.log (FinitePlace.mk P y) = -(ord P y : ℝ) * weight P := by
  rw [FinitePlace.mk_apply,FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ ((P.valuation K).ne_zero_iff.mpr hy),
    NNReal.coe_zpow,NNReal.coe_natCast,Real.log_zpow,ord,Int.cast_neg,neg_neg]
  rfl

theorem prime_step (P : Place K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : P.valuation K x < P.valuation K y) :
    Real.log (FinitePlace.mk P x) + weight P ≤ Real.log (FinitePlace.mk P y) := by
  rw [ord_spec P hx,ord_spec P hy,WithZero.exp_lt_exp] at h
  have hstep : -(ord P x : ℝ) + 1 ≤ -(ord P y : ℝ) := by
    exact_mod_cast (show -ord P x + 1 ≤ -ord P y by omega)
  rw [finite_log_eq P hx,finite_log_eq P hy]
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hstep (weight_nonneg P)

theorem maximal_net (P : Place K) {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    {i : Fin 3} (hi : ∀ j, P.valuation K (jac t j) ≤ P.valuation K (jac t i)) (j : Fin 3) :
    Real.log (FinitePlace.mk P (jac t j)) - penalty t j P ≤
      Real.log (FinitePlace.mk P (jac t i)) - penalty t i P := by
  rcases (hi j).eq_or_lt with h|h
  · have hj := fun k => (hi k).trans h.ge
    have he : ord P (jac t j) = ord P (jac t i) := by rw [ord,ord,h]
    rw [finite_log_eq P (regular ht hs j).2,finite_log_eq P (regular ht hs i).2,he]
    simp only [penalty,maximal_unit P ht hs hj,maximal_unit P ht hs hi,le_refl]
  · have hh := prime_step P (regular ht hs j).2 (regular ht hs i).2 h
    have hw := weight_nonneg P
    unfold penalty
    split_ifs <;> linarith

theorem log_support {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (s : Place K → Fin 3) :
    Function.HasFiniteSupport (fun P => Real.log (FinitePlace.mk P (jac t (s P)))) := by
  refine (Set.finite_iUnion (fun i => finite_nonunit (regular ht hs i).2)).subset ?_
  intro P hp
  refine Set.mem_iUnion.mpr ⟨s P,?_⟩
  intro h
  apply hp
  change Real.log (FinitePlace.mk P (jac t (s P))) = 0
  rw [finite_log_eq P (regular ht hs (s P)).2,ord,h]
  simp

theorem penalty_support {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (s : Place K → Fin 3) :
    Function.HasFiniteSupport (fun P => penalty t (s P) P) := by
  refine (Set.finite_iUnion (fun i => finite_nonunit (regular ht hs i).1)).subset ?_
  intro P hp
  refine Set.mem_iUnion.mpr ⟨s P,?_⟩
  intro h
  exact hp (by change penalty t (s P) P = 0; rw [penalty,ite_eq_left h])

theorem finite_net_le {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (s q : Place K → Fin 3)
    (hq : ∀ (P : Place K) j, P.valuation K (jac t j) ≤ P.valuation K (jac t (q P))) :
    finiteLog t s - (∑ᶠ P, penalty t (s P) P) ≤
      finiteLog t q - (∑ᶠ P, penalty t (q P) P) := by
  rw [finiteLog,finiteLog,← finsum_sub_distrib (log_support ht hs s) (penalty_support ht hs s),
    ← finsum_sub_distrib (log_support ht hs q) (penalty_support ht hs q)]
  exact finsum_le_finsum ((log_support ht hs s).sub (penalty_support ht hs s))
    ((log_support ht hs q).sub (penalty_support ht hs q))
    fun P => maximal_net P ht hs (hq P) (s P)

theorem score_le {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (r : InfinitePlace K → Fin 3) (s : Place K → Fin 3) :
    score t r s ≤ logHeight (jac t) - truncated (jac t) := by
  obtain ⟨q,hq,hp⟩ := select_finite ht hs
  have hf := finite_net_le ht hs s q hq
  rw [hp] at hf
  have he (P : Place K) : (⨆ j, FinitePlace.mk P (jac t j)) =
      FinitePlace.mk P (jac t (q P)) := by
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ (fun _ hw => ⟨q P,hw⟩)
    intro j
    rw [FinitePlace.mk_apply,FinitePlace.mk_apply,FinitePlace.norm_embedding',
      FinitePlace.norm_embedding']
    exact (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal P)).monotone (hq P j)
  rw [score,height_places (regular ht hs 0).2,add_sub_assoc,add_sub_assoc]
  simp_rw [he]
  refine add_le_add (Finset.sum_le_sum fun v _ => ?_) hf
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (v.val.pos (regular ht hs (r v)).2)
      (le_ciSup (Finite.bddAbove_range (fun j : Fin 3 => v (jac t j))) (r v)))
    (Nat.cast_nonneg _)

theorem score_max {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    IsGreatest {z : ℝ | ∃ r s, score t r s = z}
      (logHeight (jac t) - truncated (jac t)) := by
  refine ⟨select_score ht hs,?_⟩
  rintro _ ⟨r,s,rfl⟩
  exact score_le ht hs r s

/-- The budget for changes of chart is stated entirely in terms of
local logarithmic derivatives. It is not proved by the maximum formula. -/
def SwitchBound (K : Type*) [Field K] [NumberField K] (δ : ℝ) : Prop :=
  ∃ B : ℝ, ∀ t : K, t ≠ 0 → t+1 ≠ 0 → ∀ r s,
    score t r s ≤ δ * logHeight (jac t) + B

theorem switch_iff_three_points {η : ℝ} (hη : 0 < η) :
    SwitchBound K (η/(1+η)) ↔ ThreePointBound K η := by
  have hp : 0 < 1+η := by linarith
  have he (H : ℝ) : (1+η) * (η/(1+η)*H) = η*H := by field_simp
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨(1+η)*B,fun a ha hn => ?_⟩
    obtain ⟨t,ht,hs,hH,hT⟩ := recover_height ha hn
    obtain ⟨r,s,h⟩ := select_score ht hs
    have hmul := mul_le_mul_of_nonneg_left (hB t ht hs r s) hp.le
    rw [h,mul_add (1+η) _ B,he] at hmul
    rw [hH,hT]
    linarith
  · rintro ⟨B,hB⟩
    refine ⟨B/(1+η),fun t ht hs r s => (score_le ht hs r s).trans ?_⟩
    have hsum : ∑ i, jac t i = 0 := by
      rw [Fin.sum_univ_three,add_assoc]
      exact jac_sum ht hs 0
    have h := hB _ hsum (fun i => (regular ht hs i).2)
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add (1+η) _ (B/(1+η)),he,mul_div_cancel₀ _ hp.ne']
    linarith

theorem curves_of_switch (h : ∀ δ : ℝ, 0 < δ → δ < 1 → SwitchBound K δ) :
    ∀ L : ℝ, 6 < L → CurveBound K L := by
  apply all_curves_of_three_points
  intro η hη
  have hp : 0 < 1+η := by linarith
  exact (switch_iff_three_points hη).mp (h _ (div_pos hη hp) ((div_lt_one hp).mpr (by linarith)))

end FormalDerivative.Szpiro.FieldProfile.Line
