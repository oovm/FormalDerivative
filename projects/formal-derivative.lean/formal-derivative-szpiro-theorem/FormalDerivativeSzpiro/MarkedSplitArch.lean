import FormalDerivativeSzpiro.MarkedSignedChord

/-! The signed sum saves three copies of the height of the parameter.
The radical of the two distinct factors costs at most two copies. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Filter
open scoped Classical WithZero
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def skewArchCost (a : K) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult:ℝ) * (Real.log 2 + Real.log (4 * v (4*a^3)))

theorem splitCubic_signed_sum [IsCMField K] {a : K}
    (hs : IsCMField.complexConj K a = -a) {n : ℕ} (hn : 2 ≤ n)
    (hne : splitCubic a n ^ 4 ≠ IsCMField.complexConj K (splitCubic a n ^ 4)) :
    transportArch (IsCMField.complexConj K).toRingEquiv (-(splitCubic a n ^ 4)) +
      3 * logHeight₁ (n:K) ≤ skewArchCost a := by
  let x := splitCubic a n
  let y := IsCMField.complexConj K x
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  rw [nat_height_formula K (by omega : 0 < n),totalWeight_eq_sum_mult,Nat.cast_sum,
    Finset.sum_mul,Finset.mul_sum,transportArch,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hl : (n:ℝ)^3 ≤ v.val x := splitCubic_lower hs v n
  have hx : 2 ≤ v.val x :=
    hn'.trans ((le_self_pow₀ (by linarith : (1:ℝ) ≤ n) (by decide : 3 ≠ 0)).trans hl)
  have h4 : x^4 ≠ y^4 := by rw [map_pow] at hne; exact hne
  have hh := fourth_signed_upper v.val (show v.val y = v.val x from
    IsCMField.infinitePlace_complexConj K v x) hx h4
  dsimp only at hh
  rw [show x-y = -(4*a^3) from splitCubic_difference hs n,map_neg_eq_map] at hh
  have hl' := Real.log_le_log (pow_pos hp 3) hl
  rw [Real.log_pow,Nat.cast_ofNat] at hl'
  rw [map_neg,map_pow,mul_left_comm (3:ℝ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (add_le_add_right hl' _).trans hh

theorem transport_double_credit_lower (e : K ≃+* K) {t : K}
    (ht : t ≠ 0) (hs : t+1 ≠ 0) (hne : t ≠ e t) :
    -(traceSupport t) - transportArch e t ≤
      movingRepeat t (e t) - (joint (-t) - movingSupport t (e t)) - extraContact t (e t) := by
  linarith only [transport_budget e ht hs hne,third_support_le_height ht hs]

end FormalDerivative.Szpiro.FieldProfile.Line
