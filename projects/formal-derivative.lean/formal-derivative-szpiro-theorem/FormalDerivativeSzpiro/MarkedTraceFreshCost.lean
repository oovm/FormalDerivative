import FormalDerivativeSzpiro.MarkedTraceFresh

/-! Discounting the order of two at every prime costs at most its height. For rational factors at least one, the reciprocal has no infinite-place contribution. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def inverseArch (z : K) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult:ℝ) * Real.posLog (v z⁻¹)

theorem trace_inverse_order (P : Place K) {z : K} (hz : z ≠ 0) : ord P z⁻¹ = -ord P z := by
  have h := ord_mul P hz (inv_ne_zero hz)
  rw [mul_inv_cancel₀ hz] at h
  have ho : ord P 1 = 0 := by simp [ord]
  omega

theorem fresh_local_cost (P : Place K) {z : K} (hz : z ≠ 0) :
    Real.posLog (FinitePlace.mk P z⁻¹) - firstLayer P z⁻¹ ≤
      (freshOrder P z : ℝ)*weight P + Real.posLog (FinitePlace.mk P (2:K)⁻¹) := by
  have h2 : (2:K) ≠ 0 := by norm_num
  have h := trace_two_nonneg P
  rw [repeat_local P (inv_ne_zero hz),denOrder,trace_inverse_order P hz]
  have he : Real.posLog (FinitePlace.mk P (2:K)⁻¹) = (ord P 2 : ℝ)*weight P := by
    rw [Real.posLog,finite_log_eq P (inv_ne_zero h2),trace_inverse_order P h2,
      Int.cast_neg,neg_neg,max_eq_right (mul_nonneg (by exact_mod_cast h : 0 ≤ (ord P 2:ℝ)) (weight_nonneg P))]
  rw [he,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg P)
  unfold freshOrder
  exact_mod_cast (show max 0 (max 0 (- -ord P z)-1) ≤
    max 0 (ord P z-1-ord P 2) + ord P 2 by omega)

theorem fresh_global_cost {z : K} (hz : z ≠ 0) :
    repeatMass z⁻¹ ≤ inverseArch z + freshMass ∅ z + logHeight₁ (2:K) := by
  have h2 : (2:K)⁻¹ ≠ 0 := inv_ne_zero (by norm_num)
  have hf := fresh_order_support hz
  have hh : Function.HasFiniteSupport (fun P : Place K => Real.posLog (FinitePlace.mk P z⁻¹)) :=
    positive_terms (inv_ne_zero hz)
  have hr := firstLayer_terms (inv_ne_zero hz)
  have hi : Function.HasFiniteSupport (fun P : Place K => Real.posLog (FinitePlace.mk P (2:K)⁻¹)) :=
    positive_terms h2
  have hle : (∑ᶠ P : Place K, (Real.posLog (FinitePlace.mk P z⁻¹) - firstLayer P z⁻¹)) ≤
      ∑ᶠ P : Place K, ((freshOrder P z : ℝ)*weight P + Real.posLog (FinitePlace.mk P (2:K)⁻¹)) :=
    finsum_le_finsum (Function.HasFiniteSupport.sub hh hr) (hf.add hi) fun P => fresh_local_cost P hz
  rw [finsum_sub_distrib hh hr,finsum_add_distrib hf hi] at hle
  have hn : 0 ≤ ∑ v : InfinitePlace K, (v.mult:ℝ)*Real.posLog (v (2:K)⁻¹) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  rw [repeat_eq (inv_ne_zero hz),← sum_positive z⁻¹,
    ← logHeight₁_inv (2:K),← sum_positive (2:K)⁻¹]
  change inverseArch z + (∑ᶠ P : Place K, Real.posLog (FinitePlace.mk P z⁻¹)) -
      (∑ᶠ P : Place K, firstLayer P z⁻¹) ≤ inverseArch z + freshMass ∅ z +
      ((∑ v : InfinitePlace K, (v.mult:ℝ)*Real.posLog (v (2:K)⁻¹)) +
        ∑ᶠ P : Place K, Real.posLog (FinitePlace.mk P (2:K)⁻¹))
  have hfresh : freshMass ∅ z = ∑ᶠ P : Place K, (freshOrder P z:ℝ)*weight P := by
    exact finsum_congr fun P => ite_eq_right (Finset.notMem_empty P)
  rw [hfresh,add_sub_assoc,add_assoc (inverseArch z)]
  exact add_le_add_right (hle.trans (add_le_add_right (le_add_of_nonneg_left hn) _)) _

theorem fresh_rational_cost {z : ℚ} (hz : 1 ≤ z) :
    repeatMass z⁻¹ ≤ freshMass ∅ z + logHeight₁ (2:ℚ) := by
  have hp := zero_lt_one.trans_le hz
  have h0 : inverseArch z = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    have he : Real.posLog (v z⁻¹) = 0 := by
      rw [Real.posLog_eq_zero_iff,Rat.infinitePlace_apply,abs_of_pos (by positivity : 0 < z⁻¹),
        abs_of_pos (by positivity : 0 < ((z⁻¹:ℚ):ℝ))]
      exact_mod_cast inv_le_one_of_one_le₀ hz
    rw [he,mul_zero]
  simpa only [h0,zero_add] using fresh_global_cost hp.ne'

end FormalDerivative.Szpiro.FieldProfile.Line
