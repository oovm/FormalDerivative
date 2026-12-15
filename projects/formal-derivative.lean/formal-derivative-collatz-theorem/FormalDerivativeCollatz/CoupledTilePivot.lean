import FormalDerivativeCollatz.CoupledTileExit

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Translations of a least binary exponent give an upper triangular block.
    A linear dependence would be visible at the first index with nonzero weight. -/
theorem tile_pivot_independent {K : Type*} [Field K] {n : ℕ}
    (row : Fin n → Fin n → K)
    (hdiag : ∀ i, row i i ≠ 0) (htri : ∀ i j, j < i → row i j = 0)
    (w : Fin n → K) (he : ∀ j, ∑ i, w i * row i j = 0) :
    ∀ i, w i = 0 := by
  classical
  by_contra! h
  let I : Finset (Fin n) := univ.filter (fun i => w i ≠ 0)
  have hn : I.Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  let j := I.min' hn
  have hj : w j ≠ 0 := (mem_filter.mp (I.min'_mem hn)).2
  have hz := he j
  rw [sum_eq_single j] at hz
  · exact mul_ne_zero hj (hdiag j) hz
  · intro i _ hij
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · have hw : w i = 0 := by
        by_contra hi
        exact (not_le.mpr hlt) (I.min'_le i (mem_filter.mpr ⟨mem_univ i,hi⟩))
      rw [hw,zero_mul]
    · rw [htri i j hlt,mul_zero]
  · simp

/-- At an actual cut, every ordinary offset is inserted with a binary time
    and an odd count whose sum cannot exceed that cut. -/
theorem tile_clock_extend {a p t : ℕ} (h : a+p ≤ t) (x l : ℕ) :
    a + (p + oddSteps l (shortcut^[t] x)) ≤ t+l ∧
      t + oddSteps l (shortcut^[t] x) ≤ t+l := by
  have ho := prefix_odds_le l (shortcut^[t] x)
  omega

/-- Once the least binary label has advanced, the remaining ternary powers
    and the surplus binary labels share a single budget, even after clearing
    a common denominator. -/
theorem tile_monomial_cap {s p t h c : ℕ} (hs : t ≤ s+h) (hp : s+p ≤ t+c) :
    (2:ℤ)^s * 3^p ≤ 2^t * 3^(h+c) := by
  by_cases ht : s ≤ t
  · have he : p ≤ h+c := by omega
    exact mul_le_mul (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) ht)
      (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) he) (by positivity) (by positivity)
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_of_not_ge ht)
    have hb : d+p ≤ h+c := by omega
    rw [hd,pow_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      (2:ℤ)^d * 3^p ≤ 3^d * 3^p :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by decide) (by decide) _) (by positivity)
      _ ≤ 3^(h+c) := by rw [← pow_add]; exact pow_le_pow_right₀ (by decide) hb

/-- No lower estimate for the clearing factor beyond integrality is needed.
    Terms of either sign and a different atom at every index are allowed. -/
theorem tile_endpoint_cap {n t h c : ℕ} {D z H : ℤ}
    (s p : Fin n → ℕ) (A : Fin n → ℤ) (hd : D ≠ 0) (hH : 0 ≤ H)
    (hs : ∀ i, t ≤ s i + h) (hp : ∀ i, s i + p i ≤ t+c)
    (ha : ∀ i, |A i| ≤ H)
    (he : D * (2^t * z) = ∑ i, (2:ℤ)^s i * 3^p i * A i) :
    |z| ≤ n * 3^(h+c) * H := by
  have hD : 1 ≤ |D| := by
    have := abs_pos.mpr hd
    omega
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < 2^t by positivity)
  calc
    (2:ℤ)^t * |z| ≤ |D * (2^t * z)| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (show (0:ℤ) ≤ 2^t by positivity)]
      exact le_mul_of_one_le_left (by positivity) hD
    _ ≤ ∑ _ : Fin n, ((2:ℤ)^t * 3^(h+c) * H) := by
      rw [he]
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (show (0:ℤ) ≤ 2^s i * 3^p i by positivity)]
      exact mul_le_mul (tile_monomial_cap (hs i) (hp i)) (ha i)
        (abs_nonneg _) (by positivity)
    _ = 2^t * (n * 3^(h+c) * H) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

end FormalDerivativeCollatz.Coupling
