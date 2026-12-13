import FormalDerivativeRiemann.DedekindValueCriterion

/-!
# 多项式取值的素因子读数：首次整除、额外重数与窗口外贡献
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- 对样本中的一个取值，只读窗口内每个素数的第一次整除。零值命中整个窗口。 -/
noncomputable def firstHit (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ p ∈ S with p.Prime, if (p:ℤ) ∣ a then w p else 0

noncomputable def extraHit (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ p ∈ a.natAbs.primeFactors with p ∈ S, ((a.natAbs.factorization p - 1 : ℕ):ℝ) * w p

noncomputable def outsideHit (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ p ∈ a.natAbs.primeFactors with p ∉ S, (a.natAbs.factorization p:ℝ) * w p

theorem firstHit_zero (S : Finset ℕ) (w : ℕ → ℝ) :
    firstHit S w 0 = ∑ p ∈ S with p.Prime, w p := by simp [firstHit]

theorem firstHit_nonzero (S : Finset ℕ) (w : ℕ → ℝ) {a : ℤ} (ha : a ≠ 0) :
    firstHit S w a = ∑ p ∈ a.natAbs.primeFactors with p ∈ S, w p := by
  unfold firstHit
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  have he : (p:ℤ) ∣ a ↔ p ∣ a.natAbs := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  have hz := Int.natAbs_ne_zero.mpr ha
  simp only [mem_filter,Nat.mem_primeFactors,he]
  tauto

theorem value_factor_split (S : Finset ℕ) (w : ℕ → ℝ) {a : ℤ} (ha : a ≠ 0) :
    (∑ p ∈ a.natAbs.primeFactors, (a.natAbs.factorization p:ℝ) * w p) =
      firstHit S w a + extraHit S w a + outsideHit S w a := by
  rw [← sum_filter_add_sum_filter_not _ (fun p => p ∈ S),firstHit_nonzero S w ha,
    extraHit,outsideHit,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro p hp
  obtain ⟨h,hd,hz⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
  rw [Nat.cast_sub (h.factorization_pos_of_dvd hz hd),Nat.cast_one]
  ring

theorem value_log_split (S : Finset ℕ) {a : ℤ} (ha : a ≠ 0) :
    Real.log a.natAbs = firstHit S (fun p => Real.log p) a +
      extraHit S (fun p => Real.log p) a + outsideHit S (fun p => Real.log p) a := by
  rw [← value_factor_split S _ ha]
  have he := Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr ha)
  rw [Nat.prod_factorization_eq_prod_primeFactors] at he
  conv_lhs => rw [← he, Nat.cast_prod]
  rw [Real.log_prod]
  · apply sum_congr rfl
    intro p _
    rw [Nat.cast_pow,Real.log_pow]
  · intro p hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)

end FormalDerivativeRiemann.Dedekind
