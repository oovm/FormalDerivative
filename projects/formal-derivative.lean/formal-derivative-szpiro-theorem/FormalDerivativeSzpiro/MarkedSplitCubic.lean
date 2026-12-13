import FormalDerivativeSzpiro.MarkedShiftSupport

/-! These split cubics have degree three but only two distinct factors.
Conjugation moves them by a fixed nonzero displacement. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Filter
open scoped Classical WithZero
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

noncomputable def splitCubic (a : K) (n : ℕ) : K := ((n:K)+a)^2 * ((n:K)+ -(2*a))

theorem cm_skew_element (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    ∃ a : K, a ≠ 0 ∧ IsCMField.complexConj K a = -a := by
  obtain ⟨b,hb⟩ : ∃ b : K, b ≠ IsCMField.complexConj K b := by
    by_contra! h
    apply IsCMField.complexConj_ne_one K
    ext b
    exact (h b).symm
  refine ⟨_,sub_ne_zero.mpr hb,?_⟩
  rw [map_sub,IsCMField.complexConj_apply_apply,neg_sub]

theorem splitCubic_difference {a : K} (ha : IsCMField.complexConj K a = -a) (n : ℕ) :
    splitCubic a n - IsCMField.complexConj K (splitCubic a n) = -(4*a^3) := by
  simp only [splitCubic,map_mul,map_add,map_pow,map_natCast,map_neg,map_ofNat,ha]
  ring

theorem cm_shift_lower {a : K} (ha : IsCMField.complexConj K a = -a)
    (v : InfinitePlace K) (n : ℕ) : (n:ℝ) ≤ v ((n:K)+a) := by
  have he := IsCMField.infinitePlace_complexConj K v ((n:K)+a)
  rw [map_add,map_natCast,ha] at he
  have h : v ((n:K)+a+((n:K)+ -a)) ≤ v ((n:K)+a) + v ((n:K)+ -a) := v.val.add_le _ _
  rw [he,show (n:K)+a+((n:K)+ -a) = ↑(n+n) by push_cast; ring,v.map_natCast,Nat.cast_add] at h
  linarith only [h]

theorem splitCubic_lower {a : K} (ha : IsCMField.complexConj K a = -a)
    (v : InfinitePlace K) (n : ℕ) : (n:ℝ)^3 ≤ v (splitCubic a n) := by
  have hb : IsCMField.complexConj K (-(2*a)) = -(-(2*a)) := by simp [ha]
  rw [splitCubic,map_mul,map_pow,show (n:ℝ)^3 = (n:ℝ)^2*n by ring]
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (cm_shift_lower ha v n) 2)
    (cm_shift_lower hb v n) (Nat.cast_nonneg _) (sq_nonneg _)

theorem splitCubic_costs {a : K} (ha : a ≠ 0) (n : ℕ) (hx : splitCubic a n ≠ 0) :
    traceSupport (-(splitCubic a n ^ 4)) ≤ 2 * logHeight₁ (n:K) +
      (logHeight₁ a + logHeight₁ (-(2*a)) + 2 * (totalWeight K * Real.log 2) +
        chartRad a + chartRad (-(2*a))) ∧
    logHeight₁ (splitCubic a n ^ 4) ≤ 12 * logHeight₁ (n:K) +
      4 * (2 * logHeight₁ a + logHeight₁ (-(2*a)) + 3 * (totalWeight K * Real.log 2)) := by
  let b := -(2*a)
  have hb : b ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) ha)
  have hl : (n:K)+a ≠ 0 := fun he => hx (by simp [splitCubic,he])
  have hr : (n:K)+b ≠ 0 := fun he => hx (by rw [splitCubic,he,mul_zero])
  constructor
  · rw [traceSupport_neg_power _ (by decide : 0 < 4),splitCubic]
    have hp : traceSupport (((n:K)+a)^2) = traceSupport ((n:K)+a) := by
      rw [traceSupport,← inv_pow,chartRad_pos_power _ (by decide : 0 < 2),
        chartRad_pos_power _ (by decide : 0 < 2),traceSupport]
    apply (traceSupport_mul_le (pow_ne_zero _ hl) hr).trans
    rw [hp]
    linarith only [traceSupport_shift_le ha n hl,traceSupport_shift_le hb n hr]
  · have hm := logHeight₁_mul_le (((n:K)+a)^2) ((n:K)+b)
    rw [logHeight₁_pow] at hm
    rw [logHeight₁_pow,splitCubic]
    norm_num only [Nat.cast_ofNat] at hm ⊢
    linarith only [hm,logHeight₁_add_le (n:K) a,logHeight₁_add_le (n:K) b]

end FormalDerivative.Szpiro.FieldProfile.Line
