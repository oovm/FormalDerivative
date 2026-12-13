import FormalDerivativeRiemann.DedekindBandDichotomy

/-! A single prime cannot supply a macroscopic jump. Both multiplicities use the same degree bound and the same local price. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem bandPrime_price {n p k d : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hlo : n ≤ 6*p) (hhi : p ≤ 2*n) (hk : k ≤ d) :
    (k:ℝ) * Real.log p * ((p:ℝ)-1)/(p:ℝ)^2 ≤
      6 * d * Real.log (2*(n:ℝ)) / n := by
  have h₁ : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have h₂ : (p:ℝ) ≤ 2*n := by exact_mod_cast hhi
  have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (n:ℝ) ≤ 6*p := by exact_mod_cast hlo
  have hl := Real.log_nonneg h₁
  have hl' := Real.log_nonneg (h₁.trans h₂)
  have hw := mul_le_mul (Nat.cast_le.mpr hk : (k:ℝ) ≤ d)
    (Real.log_le_log hp₀ h₂) hl (Nat.cast_nonneg _)
  calc
    _ ≤ (d:ℝ) * Real.log (2*(n:ℝ)) * p / (p:ℝ)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul hw (by linarith)
        (sub_nonneg.mpr h₁) (by positivity)) (sq_nonneg _)
    _ = (d:ℝ) * Real.log (2*(n:ℝ)) / p := by field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ hp₀ hn₀]
      linarith only [mul_le_mul_of_nonneg_left hn₁ (mul_nonneg (Nat.cast_nonneg d) hl')]

theorem bandPrime_sum {n i j d : ℕ} (hn : 2 ≤ n) (hi : n ≤ 6*i) (hj : j ≤ 2*n)
    (k : ℕ → ℕ) (hk : ∀ p : ℕ, p.Prime → k p ≤ d) :
    (∑ p ∈ Nat.primesLE j \ Nat.primesLE i,
      (k p:ℝ) * Real.log p * ((p:ℝ)-1)/(p:ℝ)^2) ≤
        ((j-i:ℕ):ℝ) * (6 * d * Real.log (2*(n:ℝ)) / n) := by
  have hmem (p : ℕ) (h : p ∈ Nat.primesLE j \ Nat.primesLE i) :
      p ∈ Ioc i j ∧ p.Prime := by
    obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp h).1
    have hl : i < p := lt_of_not_ge fun hle =>
      (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨hle,hp⟩)
    exact ⟨mem_Ioc.mpr ⟨hl,hu⟩,hp⟩
  have hc := card_le_card (show Nat.primesLE j \ Nat.primesLE i ⊆ Ioc i j from
    fun p h => (hmem p h).1)
  rw [Nat.card_Ioc] at hc
  have hl := Real.log_nonneg (show 1 ≤ 2*(n:ℝ) by
    exact_mod_cast (show 1 ≤ 2*n by omega))
  refine (sum_le_card_nsmul _ _ (6 * (d:ℝ) * Real.log (2*(n:ℝ)) / n) ?_).trans ?_
  · intro p h
    obtain ⟨hm,hp⟩ := hmem p h
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
    exact bandPrime_price hn hp (by omega) (by omega) (hk p hp)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

end FormalDerivativeRiemann.Dedekind
