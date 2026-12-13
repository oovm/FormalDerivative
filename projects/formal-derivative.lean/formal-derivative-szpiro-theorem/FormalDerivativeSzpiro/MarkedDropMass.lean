import FormalDerivativeSzpiro.MarkedContactDrop
import FormalDerivativeSzpiro.MarkedCoverSupport

/-! Separate the first unmatched layer, the repeated unmatched layers
and the extra diagonal contact. Each term refers to the original prime
of the marked point, not to a second independently chosen support. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height FormalDerivativeElementary
open scoped Classical WithZero
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def dropHead (t u : K) (P : Place K) : ℝ :=
  if 0 < markDrop P t u then weight P else 0

noncomputable def dropTail (t u : K) (P : Place K) : ℝ :=
  ((max 0 (markDrop P t u - 1) : ℤ) : ℝ) * weight P

noncomputable def diagonalGain (t u : K) (P : Place K) : ℝ :=
  max 0 (-lostLog t u (FinitePlace.mk P).val)

theorem markDrop_off_support (P : Place K) {t : K}
    (h : P.valuation K (-t) = 1 ∧ P.valuation K (1 - -t) = 1) (u : K) :
    markDrop P t u = 0 := by
  rw [Valuation.map_neg,sub_neg_eq_add,add_comm (1:K) t] at h
  have ha : ord P t = 0 := by simp [ord,h.1]
  have hb : ord P (t+1) = 0 := by simp [ord,h.2]
  unfold markDrop denOrder
  omega

theorem dropHead_le_fee (P : Place K) (t u : K) : dropHead t u P ≤ markedFee P (-t) := by
  unfold markedFee dropHead
  split_ifs with hd h h
  · exact False.elim (hd.ne' (markDrop_off_support P h u))
  · exact le_rfl
  · exact le_rfl
  · exact weight_nonneg P

theorem markDrop_terms {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (u : K) :
    Function.HasFiniteSupport (fun P => markDrop P t u) := by
  have hn : 1 - -t ≠ 0 := by rwa [sub_neg_eq_add,add_comm]
  refine ((finite_nonunit (neg_ne_zero.mpr ht)).union (finite_nonunit hn)).subset ?_
  intro P hp
  by_contra h
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at h
  exact hp (markDrop_off_support P h u)

theorem dropHead_terms {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (u : K) :
    Function.HasFiniteSupport (dropHead t u) := by
  refine (markDrop_terms ht hs u).subset ?_
  intro P hp h
  exact hp (by simp [dropHead,show markDrop P t u = 0 from h])

theorem dropTail_terms {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (u : K) :
    Function.HasFiniteSupport (dropTail t u) := by
  refine (markDrop_terms ht hs u).subset ?_
  intro P hp h
  exact hp (by norm_num [dropTail,show markDrop P t u = 0 from h])

theorem diagonalGain_terms {t u : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (hu : u ≠ 0) (hne : t ≠ u) : Function.HasFiniteSupport (diagonalGain t u) := by
  have h : finiteTerms (lostLog t u) := (boundary_terms ht hs).sub (chord_terms ht hu hne)
  refine Set.Finite.subset h ?_
  intro P hp he
  exact hp (by simp [diagonalGain,show lostLog t u (FinitePlace.mk P).val = 0 from he])

theorem drop_decomposition (P : Place K) {t u : K}
    (ht : t ≠ 0) (hs : t+1 ≠ 0) (hu : u ≠ 0) (hv : u+1 ≠ 0) (hne : t ≠ u) :
    lostLog t u (FinitePlace.mk P).val + diagonalGain t u P =
      dropHead t u P + dropTail t u P := by
  have hpos : lostLog t u (FinitePlace.mk P).val + diagonalGain t u P =
      (markDrop P t u : ℝ) * weight P := by
    rw [diagonalGain,markDrop_eq_loss P ht hs hu hv hne,lost_order P ht hs hu hne,
      Int.cast_max,Int.cast_zero,max_mul_of_nonneg _ _ (weight_nonneg P),zero_mul]
    simp only [max_def]
    split_ifs <;> linarith
  rw [hpos,dropHead,dropTail]
  have hn : 0 ≤ markDrop P t u := le_max_left _ _
  split
  · rw [max_eq_right (by omega : 0 ≤ markDrop P t u - 1)]
    push_cast
    ring
  · rw [show markDrop P t u = 0 by omega]
    norm_num

end FormalDerivative.Szpiro.FieldProfile.Line
