import FormalDerivativeCollatz.CoupledRelaxation

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- A finite bound with a single constant for every offset of at most r bits. -/
theorem wide_shift : ∃ C : ℝ, 0 < C ∧ ∀ k r h : ℕ, h ≤ 2^r →
    Real.sqrt k * survival k (0,h) ≤ C * Real.sqrt ((r:ℝ)+1) := by
  obtain ⟨U,B,hu,hb,hB⟩ := controlled_reserve
  refine ⟨30000+136*B,by positivity,fun k r h hh => ?_⟩
  have h1 : 1 ≤ Real.sqrt ((r:ℝ)+1) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ r+1 by simp)
  have hs : Real.sqrt ↑(50*r:ℕ) ≤ 8*Real.sqrt ((r:ℝ)+1) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    linarith only [Nat.cast_nonneg r (α := ℝ)]
  have hx := mul_le_mul_of_nonneg_left (survival_bounds k (0,(h:ℤ))).2 (Real.sqrt_nonneg k)
  have hy := mul_le_mul_of_nonneg_left h1 hb
  by_cases hk : 50*r ≤ k
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
    have hz := offset_relaxation hu hB (50*r) n (0,h)
    simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at hz
    have hsum : Real.sqrt ↑(50*r+n:ℕ) ≤ Real.sqrt ↑(50*r:ℕ) + Real.sqrt n := by
      rw [Nat.cast_add]
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity),add_sq,Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      linarith only [mul_nonneg (Real.sqrt_nonneg ↑(50*r:ℕ)) (Real.sqrt_nonneg n)]
    linarith only [hz,small_after_digits hh,hs,h1,hy,
      mul_le_mul_of_nonneg_right hsum (survival_bounds (50*r+n) (0,(h:ℤ))).1,
      mul_le_mul_of_nonneg_left (survival_bounds (50*r+n) (0,(h:ℤ))).2
        (Real.sqrt_nonneg ↑(50*r:ℕ))]
  · have hk' : (k:ℝ) ≤ ↑(50*r:ℕ) := by exact_mod_cast (lt_of_not_ge hk).le
    linarith only [hx,Real.sqrt_le_sqrt hk',hs,h1,hy,hb]

noncomputable def pairMiss (k h a N : ℕ) : ℝ :=
  ∑ t ∈ range N, failure k (a+t) (a+t+h) 0 0

theorem pair_interval (k h a N : ℕ) :
    pairMiss k h a N ≤ (N + (2:ℝ)^k) * survival k (0,h) := by
  have hb (q : ℕ) : pairMiss k h a (2^k*q) = ((2:ℝ)^k*q) * survival k (0,h) := by
    induction q with
    | zero => simp [pairMiss]
    | succ q ih =>
      unfold pairMiss at *
      rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ]
      simp only [← add_assoc]
      rw [pair_exact]
      ring
  let q := N / 2^k + 1
  have hl : N ≤ 2^k*q := by
    unfold q
    rw [Nat.mul_succ]
    have := Nat.mod_lt N (Nat.two_pow_pos k)
    have := Nat.div_add_mod N (2^k)
    omega
  have hh : (2:ℝ)^k*q ≤ N + (2:ℝ)^k := by
    exact_mod_cast (show 2^k*q ≤ N+2^k by
      unfold q
      rw [Nat.mul_succ]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _)
  refine le_trans (b := pairMiss k h a (2^k*q)) ?_ ?_
  · exact sum_le_sum_of_subset_of_nonneg (range_mono hl)
      (fun _ _ _ => by unfold failure; split <;> norm_num)
  · rw [hb]
    exact mul_le_mul_of_nonneg_right hh (survival_bounds _ _).1

theorem uniform_shift : ∃ C : ℝ, 0 < C ∧ ∀ k r h a N : ℕ, h ≤ 2^r →
    Real.sqrt k * pairMiss k h a N ≤ C * Real.sqrt ((r:ℝ)+1) * (N + (2:ℝ)^k) := by
  obtain ⟨C,hc,hh⟩ := wide_shift
  refine ⟨C,hc,fun k r h a N hr => ?_⟩
  refine (mul_le_mul_of_nonneg_left (pair_interval k h a N) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_comm (N + (2:ℝ)^k),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh k r h hr) (by positivity)

end FormalDerivativeCollatz.Coupling
