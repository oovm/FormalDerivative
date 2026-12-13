import FormalDerivativeRiemann.DedekindNonvanishingTranslate

/-!
# 与同长度阶乘逐素数比较：无根恰好给出全部负项
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

def valueProduct (P : ℤ[X]) (N : ℕ) : ℕ := ∏ k ∈ range N, (P.eval (k:ℤ)).natAbs

theorem sampleProduct_eq_valueProduct {P : ℤ[X]} (hn : ∀ k : ℕ, P.eval (k:ℤ) ≠ 0)
    (S : Finset ℕ) (N : ℕ) : sampleProduct P S N = valueProduct P N := by
  refine prod_congr rfl fun k _ => ?_
  exact ite_eq_right (hn k)

theorem factorial_missing_order {P : ℤ[X]} (hn : ∀ k : ℕ, P.eval (k:ℤ) ≠ 0)
    {p : ℕ} (hp : p.Prime) (hs : SimpleValuePrime P p) (N : ℕ) :
    N.factorial.factorization p - (valueProduct P N).factorization p =
      if residueRootCount P p = 0 then N.factorial.factorization p else 0 := by
  rw [← sampleProduct_eq_valueProduct hn ∅]
  split
  · rename_i hz
    rw [sampleProduct_order_of_no_root hp hz,Nat.sub_zero]
  · rename_i hz
    apply Nat.sub_eq_zero_of_le
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz)).trans
      (sampleProduct_factorial_lower hp hs (fun k _ => hn k) _)

theorem factorial_surplus_lower {P : ℤ[X]} (hn : ∀ k : ℕ, P.eval (k:ℤ) ≠ 0)
    {p : ℕ} (hp : p.Prime) (hs : SimpleValuePrime P p) (N : ℕ) :
    (residueRootCount P p - 1) * N.factorial.factorization p ≤
      (valueProduct P N).factorization p - N.factorial.factorization p := by
  rw [← sampleProduct_eq_valueProduct hn ∅,Nat.sub_mul,one_mul]
  exact Nat.sub_le_sub_right (sampleProduct_factorial_lower hp hs (fun k _ => hn k) _) _

noncomputable def factorialWindow (c : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ momentWindow c n with p.Prime,
    ((sampleLength c n).factorial.factorization p:ℝ) * sampleWeight c n p

noncomputable def missingWindow (P : ℤ[X]) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ momentWindow c n with p.Prime,
    (if residueRootCount P p = 0 then ((sampleLength c n).factorial.factorization p:ℝ) else 0) *
      sampleWeight c n p

noncomputable def surplusWindow (P : ℤ[X]) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ momentWindow c n with p.Prime,
    (((valueProduct P (sampleLength c n)).factorization p -
      (sampleLength c n).factorial.factorization p : ℕ):ℝ) * sampleWeight c n p

theorem eventually_factorial_balance {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P)
    (hn : ∀ k : ℕ, P.eval (k:ℤ) ≠ 0) {c : ℝ} (hc : 4 < c) :
    ∀ᶠ n : ℕ in atTop, valuationWindow P c n + missingWindow P c n =
      factorialWindow c n + surplusWindow P c n := by
  obtain ⟨m,hms⟩ := eventually_atTop.1 (eventually_simpleValuePrime hm hi)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((c+2)*Real.log m/Real.log 2))] with n h
  rw [valuationWindow_eq_product,sampleProduct_eq_valueProduct hn,missingWindow,
    factorialWindow,surplusWindow,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  have hs := hms p (window_above_threshold hc ((div_lt_iff₀ hl).mp h) h₁).le
  have hsub := factorial_missing_order hn h₂ hs (sampleLength c n)
  rw [← add_mul,← add_mul]
  have he (u v : ℕ) : (u:ℝ) + ((v-u:ℕ):ℝ) = v + ((u-v:ℕ):ℝ) := by
    exact_mod_cast (by omega : u + (v-u) = v + (u-v))
  have ht := he ((valueProduct P (sampleLength c n)).factorization p)
    ((sampleLength c n).factorial.factorization p)
  rw [hsub,Nat.cast_ite,Nat.cast_zero] at ht
  rw [ht]

end FormalDerivativeRiemann.Dedekind
