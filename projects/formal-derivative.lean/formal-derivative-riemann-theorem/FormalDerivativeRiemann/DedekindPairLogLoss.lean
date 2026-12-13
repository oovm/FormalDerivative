import FormalDerivativeRiemann.DedekindPowerMonotone

/-! The quadratic truncation has a positive third-order remainder.
A single nested pair already forces a cost, unless the clipping at zero
has used up the entire Mangoldt coefficient. -/

namespace FormalDerivativeRiemann.Dedekind
open NumberField Finset FormalDerivativeElementary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem earlierMass_nonneg (n : ℕ) : 0 ≤ earlierMass K n :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem pairLogWeight_loss {n : ℕ} (hn : 1 ≤ n) :
    ‖normMangoldt K n‖ - pairLogWeight K n =
      min ‖normMangoldt K n‖
        (∑ d ∈ earlierFactors n, earlierMass K d * ‖normCount K (n/d)‖) := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have he : Real.log n * nonunitPairCount (fun j => ‖normCount K j‖) n / 2 =
      earlierMass K n + ∑ d ∈ earlierFactors n, earlierMass K d * ‖normCount K (n/d)‖ := by
    rw [← nonunitPairCount_log,earlierMass,← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [normCount_log_split K (earlierFactors_delay hd).1.le,add_mul]
  rw [pairLogWeight,mul_max_of_nonneg _ _ hlog,mul_zero,mul_sub,← mul_div_assoc,
    he,normCount_log_split K hn]
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem pairLogWeight_nested_loss {n d i : ℕ}
    (hd : d ∈ earlierFactors n) (hi : i ∈ earlierFactors d) :
    min ‖normMangoldt K n‖
      (‖normMangoldt K i‖ * ‖normCount K (d/i)‖ * ‖normCount K (n/d)‖) ≤
      ‖normMangoldt K n‖ - pairLogWeight K n := by
  have hn := Nat.one_lt_of_mem_properDivisors (mem_filter.mp hd).1
  rw [pairLogWeight_loss K hn.le]
  apply min_le_min le_rfl
  refine le_trans ?_ (single_le_sum (f := fun j => earlierMass K j * ‖normCount K (n/j)‖)
    (fun j _ => mul_nonneg (earlierMass_nonneg K j) (norm_nonneg _)) hd)
  exact mul_le_mul_of_nonneg_right
    (single_le_sum (f := fun j => ‖normMangoldt K j‖ * ‖normCount K (d/j)‖)
      (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hi) (norm_nonneg _)

theorem pairLogWeight_cube_loss {p : ℕ} (hp : p.Prime) :
    ‖normMangoldt K p‖ ≤ ‖normMangoldt K (p^3)‖ - pairLogWeight K (p^3) := by
  have h2 : p ∈ earlierFactors (p^2) := by
    exact mem_filter.mpr ⟨(Nat.mem_properDivisors_prime_pow hp 2).mpr
      ⟨1,by decide,by simp⟩,hp.one_lt⟩
  have h3 : p^2 ∈ earlierFactors (p^3) := by
    exact mem_filter.mpr ⟨(Nat.mem_properDivisors_prime_pow hp 3).mpr
      ⟨2,by decide,rfl⟩,one_lt_pow₀ hp.one_lt (by decide)⟩
  refine le_trans ?_ (pairLogWeight_nested_loss K h3 h2)
  refine le_min (normMangoldt_power_mono K p (by decide : 0 < 3)) ?_
  have he : p^3 / p^2 = p := Nat.div_eq_of_eq_mul_right (pow_pos hp.pos 2) (pow_succ _ _)
  have he' : p^2 / p = p := Nat.div_eq_of_eq_mul_right hp.pos (sq _)
  rw [he,he']
  by_cases h0 : ‖normCount K p‖ = 0
  · have hz := normCount_log_split K hp.one_le
    rw [h0,mul_zero] at hz
    rw [h0,mul_zero]
    linarith only [hz,earlierMass_nonneg K p]
  have h1 : 1 ≤ ‖normCount K p‖ := by
    rw [normCount_apply K hp.ne_zero,Complex.norm_natCast] at h0 ⊢
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp h0)
  exact (le_mul_of_one_le_right (norm_nonneg _) h1).trans
    (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1)

end FormalDerivativeRiemann.Dedekind
