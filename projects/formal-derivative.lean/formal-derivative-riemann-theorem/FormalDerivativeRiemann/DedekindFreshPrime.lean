import FormalDerivativeRiemann.DedekindPrimeFiber

/-! Recover a fresh Euler factor from the support of the logarithmic
derivative. The same induction works with either sign of the kernel. -/
namespace FormalDerivativeRiemann.Dedekind
open Finset ArithmeticFunction NumberField Complex
set_option autoImplicit false
set_option maxHeartbeats 950000

variable (K : Type*) [Field K] [NumberField K]

theorem mangoldt_mixed_zero {p i : ℕ} (hp : p.Prime) (hi : ¬ p ∣ i) (h1 : i ≠ 1) :
    normMangoldt K (p*i) = 0 := by
  have hv : vonMangoldt (p*i) = 0 := by
    apply vonMangoldt_eq_zero_iff.mpr
    intro h
    obtain ⟨q,k,hq,hk,he⟩ := (isPrimePow_nat_iff _).mp h
    have hq' := hp.dvd_of_dvd_pow (show p ∣ q^k by rw [he]; exact dvd_mul_right _ _)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp hq'
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ'] at he
      have hh := Nat.eq_of_mul_eq_mul_left hp.pos he
      cases k with
      | zero => exact h1 (by simpa using hh.symm)
      | succ k => exact hi (hh ▸ dvd_pow_self p (Nat.succ_ne_zero k))
  exact norm_le_zero_iff.mp (by simpa only [hv,mul_zero] using normMangoldt_le_vonMangoldt K (p*i))

private theorem fresh_factor (A L : ArithmeticFunction ℂ) (ha : A 1 = 1) (hl : L 1 = 0)
    (hrec : ∀ n : ℕ, Complex.log n * A n =
      ∑ x ∈ n.divisorsAntidiagonal, L x.1 * A x.2)
    {p : ℕ} (hp : p.Prime) (hs : ∀ i, ¬p ∣ i → i ≠ 1 → L (p*i) = 0)
    {m : ℕ} (hm : ¬p ∣ m) : A (p*m) = A p * A m := by
  have hprime : Complex.log p * A p = L p := by
    have h := split_prime_fiber hp (show ¬ p ∣ 1 from hp.not_dvd_one) (fun i j => L i * A j)
    rw [mul_one,← hrec] at h
    simpa [hl,ha] using h
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
    have hlog : Complex.log ((p*m:ℕ):ℂ) = Complex.log p + Complex.log m := by
      rw [← ofReal_natCast,← ofReal_natCast p,← ofReal_natCast m,
        ← ofReal_log (Nat.cast_nonneg _),← ofReal_log (Nat.cast_nonneg _),
        ← ofReal_log (Nat.cast_nonneg _),Nat.cast_mul,
        Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hm0),ofReal_add]
    have hlp : Complex.log ((p*m:ℕ):ℂ) ≠ 0 := by
      rw [← ofReal_natCast,← ofReal_log (Nat.cast_nonneg _),ofReal_ne_zero]
      have hb : 1 < p*m := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hm0))
      exact (Real.log_pos (by exact_mod_cast hb : 1 < ((p*m:ℕ):ℝ))).ne'
    apply mul_left_cancel₀ hlp
    rw [hrec,split_prime_fiber hp hm (fun i j => L i * A j)]
    have hfirst : ∑ x ∈ m.divisorsAntidiagonal, L (p*x.1) * A x.2 = L p * A m := by
      rw [sum_eq_single_of_mem (1,m) (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hm0⟩)]
      · simp
      · rintro ⟨i,j⟩ hij hne
        have he : i*j = m := (Nat.mem_divisorsAntidiagonal.mp hij).1
        have h1 : i ≠ 1 := by rintro rfl; rw [one_mul] at he; exact hne (by rw [he])
        rw [hs i (fun h => hm (he ▸ dvd_mul_of_dvd_left h j)) h1,zero_mul]
    have hsecond : ∑ x ∈ m.divisorsAntidiagonal, L x.1 * A (p*x.2) =
        A p * (Complex.log m * A m) := by
      rw [hrec,Finset.mul_sum]
      refine sum_congr rfl ?_
      rintro ⟨i,j⟩ hij
      have he : i*j = m := (Nat.mem_divisorsAntidiagonal.mp hij).1
      change L i * A (p*j) = A p * (L i * A j)
      by_cases h1 : i = 1
      · simp [h1,hl]
      have hj : 0 < j := Nat.pos_of_ne_zero fun h => hm0 (by rw [← he,h,mul_zero])
      have hi : i ≠ 0 := fun h => hm0 (by rw [← he,h,zero_mul])
      have hjm : j < m := by
        rw [← he]
        exact lt_mul_of_one_lt_left hj (by omega)
      rw [ih j hjm (fun h => hm (he ▸ dvd_mul_of_dvd_right h i)),mul_left_comm]
    rw [hfirst,hsecond,hlog,← hprime]
    ring

theorem normCount_fresh_prime {p m : ℕ} (hp : p.Prime) (hm : ¬p ∣ m) :
    normCount K (p*m) = normCount K p * normCount K m := by
  have h1 : normMangoldt K 1 = 0 := norm_le_zero_iff.mp (by
    simpa using normMangoldt_le_vonMangoldt K 1)
  exact fresh_factor _ (normMangoldt K) (normCount_one K) h1
    (fun n => (normMangoldt_divisor_sum K n).symm) hp
    (fun _ => mangoldt_mixed_zero K hp) hm

theorem normInverse_fresh_prime {p m : ℕ} (hp : p.Prime) (hm : ¬p ∣ m) :
    normInverse K (p*m) = normInverse K p * normInverse K m := by
  have h1 : normMangoldt K 1 = 0 := norm_le_zero_iff.mp (by
    simpa using normMangoldt_le_vonMangoldt K 1)
  refine fresh_factor _ (-normMangoldt K) (normInverse_one K) (by simp [h1]) ?_ hp ?_ hm
  · intro n
    simp only [_root_.neg_apply,neg_mul,Finset.sum_neg_distrib,normInverse_divisor_sum]
  · intro i hi h
    simp only [_root_.neg_apply,mangoldt_mixed_zero K hp hi h,neg_zero]

end FormalDerivativeRiemann.Dedekind
