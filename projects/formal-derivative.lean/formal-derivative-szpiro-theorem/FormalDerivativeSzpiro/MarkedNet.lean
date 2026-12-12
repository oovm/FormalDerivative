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
  exact hp (by change penalty t (s P) P = 0; rw [penalty,if_pos h])

theorem finite_net_le {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (s q : Place K → Fin 3)
    (hq : ∀ (P : Place K) j, P.valuation K (jac t j) ≤ P.valuation K (jac t (q P))) :
    finiteLog t s - (∑ᶠ P, penalty t (s P) P) ≤
      finiteLog t q - (∑ᶠ P, penalty t (q P) P) := by
  rw [finiteLog,finiteLog,← finsum_sub_distrib (log_support ht hs s) (penalty_support ht hs s),
    ← finsum_sub_distrib (log_support ht hs q) (penalty_support ht hs q)]
  exact finsum_le_finsum ((log_support ht hs s).sub (penalty_support ht hs s))
    ((log_support ht hs q).sub (penalty_support ht hs q))
    fun P => maximal_net P ht hs (hq P) (s P)

end FormalDerivative.Szpiro.FieldProfile.Line
