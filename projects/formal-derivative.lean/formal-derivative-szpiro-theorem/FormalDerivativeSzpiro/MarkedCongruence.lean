import FormalDerivativeSzpiro.MarkedMatrixPrice

/-! A congruence becomes equality once the ideal norm exceeds the
weighted archimedean size of the same integral difference. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]

theorem principal_arch_product {a : 𝓞 K} (ha : a ≠ 0) :
    (Ideal.absNorm (Ideal.span {a}) : ℝ) =
      ∏ v : InfinitePlace K, v (a : K) ^ v.mult := by
  have hk : (a : K) ≠ 0 := by exact_mod_cast ha
  have hx : (fun _ : Fin 3 => a) ≠ 0 := fun h => ha (congrFun h 0)
  have hy : (fun _ : Fin 3 => (a : K)) ≠ 0 := fun h => hk (congrFun h 0)
  have hp : mulHeight (fun _ : Fin 3 => (a : K)) = 1 := by
    have he : (fun _ : Fin 3 => (a : K)) = (a : K) • (1 : Fin 3 → K) := by
      ext i
      simp
    rw [he, mulHeight_smul_eq_mulHeight _ hk, mulHeight_one]
  rw [NumberField.mulHeight_eq hy] at hp
  simp only [ciSup_const] at hp
  have hf : (Ideal.absNorm (Ideal.span {a}) : ℝ) *
      (∏ᶠ v : NumberField.FinitePlace K, v (a : K)) = 1 := by
    simpa only [Set.range_const, ciSup_const] using
      NumberField.absNorm_mul_finprod_finitePlace_eq_one hx
  exact mul_right_cancel₀ (right_ne_zero_of_mul (hf.trans_ne one_ne_zero)) (hf.trans hp.symm)

theorem ideal_member_cost {I : Ideal (𝓞 K)} {a : 𝓞 K} (ha : a ≠ 0) (hi : a ∈ I)
    (L : InfinitePlace K → ℝ) (hb : ∀ v : InfinitePlace K, v (a : K) ≤ Real.exp (L v)) :
    (Ideal.absNorm I : ℝ) ≤ Real.exp (∑ v : InfinitePlace K, (v.mult : ℝ) * L v) := by
  have hk : (a : K) ≠ 0 := by exact_mod_cast ha
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((I.span_singleton_le_iff_mem).mpr hi)
  have hpos : 0 < ∏ v : InfinitePlace K, v (a : K) ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (v.val.pos hk) _
  have hp : 0 < Ideal.absNorm (Ideal.span {a}) := by
    rw [← principal_arch_product ha] at hpos
    exact_mod_cast hpos
  refine le_trans (Nat.cast_le.mpr (Nat.le_of_dvd hp hd)) ?_
  rw [principal_arch_product ha, ← Real.log_le_iff_le_exp hpos,
    Real.log_prod (fun v _ => (pow_pos (v.val.pos hk) v.mult).ne')]
  apply Finset.sum_le_sum
  intro v _
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (v.val.pos hk)).mpr (hb v))
    (Nat.cast_nonneg _)

theorem lift_congruent {I : Ideal (𝓞 K)} {a b : 𝓞 K}
    (he : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b)
    (L : InfinitePlace K → ℝ)
    (hb : ∀ v : InfinitePlace K, v ((a-b : 𝓞 K) : K) ≤ Real.exp (L v))
    (hI : Real.exp (∑ v : InfinitePlace K, (v.mult : ℝ) * L v) < Ideal.absNorm I) :
    a = b := by
  by_contra h
  exact hI.not_ge (ideal_member_cost (sub_ne_zero.mpr h) (Ideal.Quotient.eq.mp he) L hb)

end FormalDerivative.Szpiro.FieldProfile.Line
