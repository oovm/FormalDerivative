module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

public section

/-! An error dominated by the ordinary Mangoldt weights, vanishing at
primes and prime squares, has a cube-root partial-sum bound. -/

namespace FormalDerivativeElementary
open Finset ArithmeticFunction Chebyshev
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem psi_after_squares :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      psi x - theta x - theta (Real.sqrt x) ≤ C * x ^ (1/3:ℝ) := by
  obtain ⟨c,hc⟩ := psi_sub_theta_le_mul_sqrt
  let A := Real.log 4 + 4
  have ha : 0 < A := by unfold A; positivity
  refine ⟨|c|+2*A,by positivity,fun x hx => ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hs : Real.sqrt (Real.sqrt x) ≤ x ^ (1/3:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hq : psi (Real.sqrt x) - theta (Real.sqrt x) ≤ |c| * x ^ (1/3:ℝ) :=
    (hc _).trans (mul_le_mul (le_abs_self _) hs (Real.sqrt_nonneg _) (abs_nonneg _))
  have h3 : psi (x ^ (3:ℝ)⁻¹) ≤ A * x ^ (1/3:ℝ) := by
    rw [one_div]
    exact psi_le_const_mul_self (by positivity)
  have h5 : psi (x ^ (5:ℝ)⁻¹) ≤ A * x ^ (1/3:ℝ) := by
    refine (psi_le_const_mul_self (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) ha.le
  have h := psi_sub_theta_le_psi_add_psi_add_psi x
  rw [← one_div (2:ℝ),← Real.sqrt_eq_rpow] at h
  linarith only [h,hq,h3,h5]

theorem mangoldt_remainder_bound (w : ℕ → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hw : ∀ n, 1 ≤ n → w n ≤ d * vonMangoldt n)
    (hp : ∀ p : ℕ, p.Prime → w p = 0) (hs : ∀ p : ℕ, p.Prime → w (p^2) = 0)
    {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, w n ≤ d * (psi x - theta x - theta (Real.sqrt x)) := by
  let S := (Ioc 0 ⌊x⌋₊).filter fun n => ¬ n.Prime
  let P := Nat.primesLE ⌊Real.sqrt x⌋₊
  let g := fun n => d * vonMangoldt n - w n
  have he : (∑ p ∈ P, g (p^2)) = d * theta (Real.sqrt x) := by
    rw [theta_eq_sum_primesLE,mul_sum]
    refine sum_congr rfl fun p h => ?_
    have hpr := (Nat.mem_primesLE.mp h).2
    unfold g
    rw [hs p hpr,sub_zero,
      vonMangoldt_apply_pow (by decide : (2:ℕ) ≠ 0),vonMangoldt_apply_prime hpr]
  have hsub : P.image (fun p => p^2) ⊆ S := by
    intro n hn
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hn
    obtain ⟨hpl,hpr⟩ := Nat.mem_primesLE.mp hp'
    have hu := (Real.le_sqrt (Nat.cast_nonneg p) (zero_le_one.trans hx)).mp
      ((Nat.le_floor_iff (Real.sqrt_nonneg _)).mp hpl)
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨pow_pos hpr.pos _,Nat.le_floor ?_⟩,?_⟩
    · simpa using hu
    · exact Nat.Prime.not_prime_pow (by decide : (2:ℕ) ≤ 2)
  have hinj : Set.InjOn (fun p : ℕ => p^2) (↑P : Set ℕ) := by
    intro p _ q _ h
    exact (Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0)) h
  have hcost : d * theta (Real.sqrt x) ≤ ∑ n ∈ S, g n := by
    rw [← he,← sum_image hinj]
    exact sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
      sub_nonneg.mpr (hw n (mem_Ioc.mp (mem_filter.mp hn).1).1)
  have heq : (∑ n ∈ S, w n) = ∑ n ∈ Icc 1 ⌊x⌋₊, w n := by
    rw [show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ by ext; simp [Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]]
    exact sum_subset (filter_subset _ _) fun n hn ho =>
      hp n (by by_contra h; exact ho (mem_filter.mpr ⟨hn,h⟩))
  unfold g at hcost
  rw [sum_sub_distrib,← mul_sum,heq] at hcost
  rw [psi_sub_theta_eq_sum_not_prime,mul_sub]
  exact le_sub_comm.mp hcost

end FormalDerivativeElementary
