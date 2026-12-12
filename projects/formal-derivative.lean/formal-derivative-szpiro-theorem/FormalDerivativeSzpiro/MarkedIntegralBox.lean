import FormalDerivativeSzpiro.MarkedPoweredList

/-! Clear denominators without charging the archimedean height twice.
The product over all embeddings is taken with its actual multiplicities. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]

theorem denominator_product (w : K) :
    ∃ (n : ℕ) (y : 𝓞 K), n ≠ 0 ∧ (n : K) * w = (y : K) ∧
      mulHeight₁ w = (n : ℝ) * ∏ v : InfinitePlace K, max (v w) 1 ^ v.mult := by
  obtain ⟨n,hn,y,hy,hI⟩ :=
    NumberField.exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow w
  refine ⟨n,y,hn,hy,?_⟩
  have hnK : (n : K) ≠ 0 := by exact_mod_cast hn
  have ratio : (y : K) / (n : K) = w := by rw [← hy, mul_div_cancel_left₀ _ hnK]
  have hp : mulHeight₁ w = mulHeight ![(y : K),(n : K)] :=
    (congrArg mulHeight₁ ratio).symm.trans (mulHeight₁_div_eq_mulHeight _ _)
  have hv (i : Fin 2) : (![y,n] i : K) = ![(y : K),(n : K)] i := by fin_cases i <;> rfl
  have hf : (n : ℝ) ^ (totalWeight K - 1) *
      (∏ᶠ v : NumberField.FinitePlace K, ⨆ i, v (![(y : K),(n : K)] i)) = 1 := by
    rw [← totalWeight_eq_finrank] at hI
    simpa [hI,hv] using
      NumberField.absNorm_mul_finprod_finitePlace_eq_one (show ![y,n] ≠ 0 by simp [hn])
  have ha (v : InfinitePlace K) :
      (⨆ i, v (![(y : K),(n : K)] i)) = (n : ℝ) * max (v w) 1 := by
    have he : v (y : K) = (n : ℝ) * v w := by rw [← hy, map_mul, v.map_natCast]
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_one]
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · exact he.le.trans (le_max_left _ _)
      · exact (v.map_natCast n).le.trans (le_max_right _ _)
    · exact max_le (Finite.le_ciSup_of_le 0 he.ge)
        (Finite.le_ciSup_of_le 1 (v.map_natCast n).ge)
  rw [hp, NumberField.mulHeight_eq (by simp [hn])]
  simp_rw [ha, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← totalWeight_eq_sum_mult,
    ← pow_sub_one_mul (totalWeight_pos K).ne']
  calc
    _ = ((n : ℝ) ^ (totalWeight K - 1) *
        (∏ᶠ v : NumberField.FinitePlace K, ⨆ i, v (![(y : K),(n : K)] i))) *
        ((n : ℝ) * ∏ v : InfinitePlace K, max (v w) 1 ^ v.mult) := by ring
    _ = _ := by rw [hf, one_mul]

theorem integral_box (w : K) (hw : w ≠ 0) :
    ∃ x y : 𝓞 K, (x : K) ≠ 0 ∧ (y : K) ≠ 0 ∧ (y : K) / (x : K) = w ∧
      ∀ v : InfinitePlace K, max (v (x : K)) (v (y : K)) ≤ Real.exp (logHeight₁ w) := by
  obtain ⟨n,y,hn,hy,hp⟩ := denominator_product w
  have hnK : (n : K) ≠ 0 := by exact_mod_cast hn
  have hyK : (y : K) ≠ 0 := hy ▸ mul_ne_zero hnK hw
  have hcast : ((n : 𝓞 K) : K) = (n : K) := by simp
  refine ⟨n,y,hcast.symm ▸ hnK,hyK,?_,fun v => ?_⟩
  · rw [hcast, ← hy, mul_div_cancel_left₀ _ hnK]
  · rw [hcast, ← hy, map_mul, v.map_natCast, logHeight₁_eq_log_mulHeight₁,
        Real.exp_log (mulHeight₁_pos _), hp, max_comm]
    have h₁ : 1 ≤ max (v w) (1 : ℝ) := le_max_right _ _
    have h₂ : max (v w) 1 ≤ ∏ u : InfinitePlace K, max (u w) 1 ^ u.mult := by
      have hm : max (v w) 1 ≤ max (v w) 1 ^ v.mult :=
        (pow_one _).symm.le.trans (pow_le_pow_right₀ h₁ InfinitePlace.mult_pos)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
      apply hm.trans
      apply le_mul_of_one_le_right (by positivity)
      have hone (S : Finset (InfinitePlace K)) :
          1 ≤ ∏ u ∈ S, max (u w) 1 ^ u.mult := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert u S hu ih =>
          rw [Finset.prod_insert hu]
          exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_right _ _)) ih
      exact hone _
    simpa only [mul_max_of_nonneg _ _ (Nat.cast_nonneg n : (0:ℝ) ≤ n), mul_one] using
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n : (0:ℝ) ≤ n)

end FormalDerivative.Szpiro.FieldProfile.Line
