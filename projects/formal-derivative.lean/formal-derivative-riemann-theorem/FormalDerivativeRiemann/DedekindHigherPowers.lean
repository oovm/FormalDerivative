import FormalDerivativeRiemann.DedekindPrimeObstruction

/-!
# 二次及以上的素理想幂在 Re s > 1/2 绝对可和
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Ideal Complex
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (K : Type*) [Field K] [NumberField K]

theorem primePower_even (s : ℂ) (P : PrimeIdeal K) (k : ℕ) :
    primePowerTerm K s P (2*k+1) = primePowerTerm K (s+s) P k := by
  have hn : absNorm P.val ≠ 0 := (zero_lt_one.trans (prime_norm_gt_one K P)).ne'
  have h : idealTerm K (s+s) P.val = (idealTerm K s P.val)^2 := by
    rw [idealTerm, idealTerm, LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), pow_two, one_div, one_div, mul_inv]
  rw [primePowerTerm, primePowerTerm, h, ← pow_mul, show 2*k+1+1 = 2*(k+1) by omega]

theorem primePower_odd (s : ℂ) (P : PrimeIdeal K) (k : ℕ) :
    primePowerTerm K s P (2*k+1+1) = primePowerTerm K (s+s) P k * idealTerm K s P.val := by
  rw [← primePower_even, primePowerTerm, primePowerTerm, pow_succ _ (2*k+1+1), mul_assoc]

noncomputable def higherTerm (s : ℂ) (x : PowerIndex K) : ℂ :=
  primePowerTerm K s x.1 (x.2+1)

theorem higherTerm_summable {s : ℂ} (hs : 1/2 < s.re) : Summable (higherTerm K s) := by
  let f (x : PowerIndex K) := ‖primePowerTerm K (s+s) x.1 x.2‖
  have hf : Summable f := (primePower_summable K (s := s+s) (by rw [add_re]; linarith)).norm
  have hf' := (summable_prod_of_nonneg (f := f) (fun _ => norm_nonneg _)).mp hf
  have hg (P : PrimeIdeal K) :
      HasSum (fun k : ℕ => ‖higherTerm K s (P,k)‖)
        ((∑' k, f (P,k)) + (∑' k, f (P,k)) * ‖idealTerm K s P.val‖) := by
    apply HasSum.even_add_odd
    · simpa only [higherTerm, primePower_even, f] using (hf'.1 P).hasSum
    · simpa only [higherTerm, primePower_odd, norm_mul, f] using
        (hf'.1 P).hasSum.mul_right ‖idealTerm K s P.val‖
  rw [← summable_norm_iff]
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun P => (hg P).summable, ?_⟩
  apply Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) _ (hf'.2.add hf'.2)
  intro P
  rw [(hg P).tsum_eq]
  exact add_le_add le_rfl (mul_le_of_le_one_right (tsum_nonneg fun _ => norm_nonneg _)
    (prime_term_norm_lt_one K (s := s) (by linarith) P).le)

end FormalDerivativeRiemann.Dedekind
