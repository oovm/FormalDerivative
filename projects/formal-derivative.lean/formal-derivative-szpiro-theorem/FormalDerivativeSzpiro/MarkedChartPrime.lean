import FormalDerivativeSzpiro.MarkedChartGap
import FormalDerivativeSzpiro.FieldCastLocal

/-! A prime ratio fails the simultaneous excess test already on the
third logarithmic chart. No assumption on the size of the prime is needed. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

theorem prime_first_layer {p : ℕ} (hp : p.Prime) :
    Real.log p ≤ chartRad (-(p:ℚ)⁻¹) := by
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hex : ∃ P : Place ℚ, 0 < ord P (p : ℚ) := by
    by_contra! h
    have he := cast_sum ℚ hp.ne_zero
    have hz : (∑ᶠ P : Place ℚ, castTerm p P) = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero
      intro P
      rw [castTerm,le_antisymm (h P) (cast_nonneg P hp.ne_zero)]
      simp
    rw [hz,Module.finrank_self,Nat.cast_one,one_mul] at he
    exact hlog.ne he
  obtain ⟨P,hP⟩ := hex
  have hd := Ideal.absNorm_dvd_absNorm_of_le
    ((P.asIdeal.span_singleton_le_iff_mem).mpr ((cast_mem P hp.ne_zero).mp hP))
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,Module.finrank_self,pow_one] at hd
  have he : Ideal.absNorm P.asIdeal = p := (hp.eq_one_or_self_of_dvd _ hd).resolve_left
    (fun h => P.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h))
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hv : 1 < P.valuation ℚ (-(p:ℚ)⁻¹) := by
    rw [Valuation.map_neg,map_inv₀,one_lt_inv₀
      (zero_lt_iff.mpr ((P.valuation ℚ).ne_zero_iff.mpr hn)),ord_spec P hn,WithZero.exp_lt_one_iff]
    omega
  let x : ℚ := -(p:ℚ)⁻¹
  let U := insert P (firstLayer_terms (neg_ne_zero.mpr (inv_ne_zero hn))).toFinset
  have hsub : Function.support (fun Q : Place ℚ => firstLayer Q x) ⊆ ↑U := by
    intro Q hQ
    exact Finset.mem_insert_of_mem (Set.Finite.mem_toFinset _ |>.mpr hQ)
  rw [chartRad,finsum_eq_sum_of_support_subset _ hsub]
  have hfirst : firstLayer P x = Real.log p := by rw [firstLayer,ite_eq_left hv,weight,he]
  rw [← hfirst]
  exact Finset.single_le_sum (f := fun Q => firstLayer Q x)
    (fun Q _ => by unfold firstLayer; split <;> simp [weight_nonneg]) (Finset.mem_insert_self _ _)

theorem prime_chart_zero {p : ℕ} (hp : p.Prime) {t : ℚ} (hr : rotate t = p) :
    repeatMass (chart t 2) = 0 := by
  have he : chart t 2 = -(p:ℚ)⁻¹ := by
    rw [← hr]
    change t/(t+1) = -(-(t+1)/t)⁻¹
    rw [inv_div,div_neg,neg_neg]
  rw [he]
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hx := neg_ne_zero.mpr (inv_ne_zero hn)
  have hl : 0 ≤ repeatMass (-(p:ℚ)⁻¹) := by
    unfold repeatMass
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
      (finsum_nonneg fun P => mul_nonneg (by positivity) (weight_nonneg P))
  apply le_antisymm _ hl
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [repeat_eq hx,logHeight₁_neg,logHeight₁_inv,Rat.logHeight₁_natCast]
  exact sub_nonpos.mpr (prime_first_layer hp)

theorem no_bad_prime_ratio {δ B : ℝ} {S : Set ℚ} {z : ℚ} {p : ℕ} (hp : p.Prime)
    (hr : rotate (-z) = p) (hd : 0 ≤ δ) (hb : archError ℚ ≤ B) :
    ¬ badPoint δ B S z := by
  intro h
  have hgap := (bad_chart_gap h).1 2
  rw [prime_chart_zero hp hr] at hgap
  have hh : 0 ≤ markedHeight z := logHeight_nonneg _
  linarith only [hgap,hb,mul_nonneg hd hh]

end FormalDerivative.Szpiro.FieldProfile.Line
