import FormalDerivativeSzpiro.MarkedPlaceTransport
import Mathlib.NumberTheory.NumberField.CMField

/-! The difference of one point and its conjugate has three expressions.
Use the one complementary to the largest homogeneous coordinate. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K : Type*} [Field K]

theorem conjugate_chord_bound (v : AbsoluteValue K ℝ) {t u : K}
    (ht : t ≠ 0) (hs : t+1 ≠ 0) (hne : t ≠ u)
    (ha : v u = v t) (hb : v (u+1) = v (t+1)) :
    lostLog t u v + peak u v - peak t v ≤ Real.log 2 := by
  have ht' := v.pos ht
  have hs' := v.pos hs
  have hd := v.pos (sub_ne_zero.mpr hne)
  let M := ⨆ i, v (affine t i)
  have hM : 0 < M := ht'.trans_le (le_ciSup
    (Finite.bddAbove_range (fun i : Fin 3 => v (affine t i))) 0)
  have hm : M * v (t-u) ≤ 2 * (v t * v (t+1)) := by
    refine (le_div_iff₀ hd).mp (ciSup_le fun i => (le_div_iff₀ hd).mpr ?_)
    fin_cases i
    · change v t * v (t-u) ≤ _
      have h := v.sub_le_add (t+1) (u+1)
      rw [add_sub_add_right_eq_sub,hb] at h
      nlinarith only [mul_le_mul_of_nonneg_left h ht'.le]
    · change v (-(t+1)) * v (t-u) ≤ _
      rw [map_neg_eq_map]
      have h := v.sub_le_add t u
      rw [ha] at h
      nlinarith only [mul_le_mul_of_nonneg_left h hs'.le]
    · change v 1 * v (t-u) ≤ _
      rw [map_one,one_mul]
      have h := v.sub_le_add (t*(u+1)) (u*(t+1))
      rw [show t*(u+1)-u*(t+1) = t-u by ring,map_mul,map_mul,ha,hb] at h
      linarith
  have hh := Real.log_le_log (mul_pos hM hd) hm
  rw [Real.log_mul hM.ne' hd.ne',Real.log_mul (by norm_num) (mul_pos ht' hs').ne',
    Real.log_mul ht'.ne' hs'.ne'] at hh
  change peak t v + Real.log (v (t-u)) ≤ _ at hh
  unfold lostLog boundaryLog chordLog
  linarith only [hh]

variable [NumberField K]

theorem transportArch_le_of_isometry (e : K ≃+* K)
    (he : ∀ (v : InfinitePlace K) (a : K), v (e a) = v a)
    {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (hne : t ≠ e t) :
    transportArch e t ≤ archError K := by
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (conjugate_chord_bound v.val ht hs hne (he v t) ?_) (Nat.cast_nonneg _)
  change v (e t + 1) = v (t+1)
  simpa only [map_add,map_one] using he v (t+1)

theorem cm_transportArch_le [IsCMField K] {t : K}
    (ht : t ≠ 0) (hs : t+1 ≠ 0) (hne : t ≠ IsCMField.complexConj K t) :
    transportArch (IsCMField.complexConj K).toRingEquiv t ≤ archError K :=
  transportArch_le_of_isometry _ (IsCMField.infinitePlace_complexConj K) ht hs hne

end FormalDerivative.Szpiro.FieldProfile.Line
