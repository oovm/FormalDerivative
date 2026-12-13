import FormalDerivativeRiemann.DedekindValueBias

/-!
# 在同一个整数样本上，交换素数窗口与整除读数
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def sampleLength (c : ℝ) (n : ℕ) : ℕ :=
  2 * 2^(n+1) * (1 + (momentWindow c n).sup id)

noncomputable def valueWindow (P : ℤ[X]) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ momentWindow c n with p.Prime,
    sampleRoots P (sampleLength c n) p * (Real.log p)^(n+1) / (p:ℝ)^c

theorem valueWindow_swap (P : ℤ[X]) (c : ℝ) (n : ℕ) :
    valueWindow P c n =
      ∑ k ∈ range (sampleLength c n), ∑ p ∈ momentWindow c n with p.Prime,
        if (p:ℤ) ∣ P.eval (k:ℤ) then
          (p:ℝ) / ((sampleLength c n:ℝ)+p) * (Real.log p)^(n+1) / (p:ℝ)^c
        else 0 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  unfold sampleRoots valueHits
  rw [Nat.cast_sum,Finset.mul_sum,Finset.sum_div,Finset.sum_mul,Finset.sum_div]
  apply sum_congr rfl
  intro k _
  split <;> simp

theorem valueWindow_le (P : ℤ[X]) (c : ℝ) (n : ℕ) :
    valueWindow P c n ≤ polynomialWindow P c n := by
  apply sum_le_sum
  intro p hp
  have h := (mem_filter.mp hp).2
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sampleRoots_le P h.pos _) (pow_nonneg hl _)) (by positivity)

theorem valueWindow_lower (P : ℤ[X]) (c : ℝ) (n : ℕ) :
    (1 - 1/(2:ℝ)^(n+1)) * polynomialWindow P c n ≤ valueWindow P c n := by
  rw [polynomialWindow,Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hm,h⟩ := mem_filter.mp hp
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  have hus : p ≤ (momentWindow c n).sup id := Finset.le_sup (f := id) hm
  have hn : 2 * 2^(n+1) * p ≤ sampleLength c n :=
    Nat.mul_le_mul_left _ (by omega)
  have hb := sampleRoots_lower P h.pos (by positivity) hn
  rw [Nat.cast_pow,Nat.cast_ofNat] at hb
  rw [← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (pow_nonneg hl _)) (by positivity)

end FormalDerivativeRiemann.Dedekind
