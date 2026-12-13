import FormalDerivativeRiemann.DedekindBandTerminal

/-! A geometric contraction closes the one-sided estimate at the same exponent, with a single constant covering every positive index. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem band_dyadic_global_upper {a : ℝ} (ha : 0 < a) (F : ℕ → ℝ)
    (h : ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ n ≥ N, 2 ≤ n →
      F n - F (n/2) ≤ D * (n:ℝ)^a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → F n ≤ C * (n:ℝ)^a := by
  obtain ⟨D,_,N,hN⟩ := h
  let q := (2:ℝ)^a
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) ha
  have hq₀ := zero_lt_one.trans hq
  let H := ∑ i ∈ range (N+2), |F i|
  let C := max H (q*D/(q-1))
  have hC : 0 ≤ C := (sum_nonneg (fun _ _ => abs_nonneg _)).trans (le_max_left H _)
  have hd : q*D ≤ C * (q-1) := (div_le_iff₀ (by linarith : 0 < q-1)).mp (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hsmall : n < N+2
    · have he : |F n| ≤ H := single_le_sum (f := fun i => |F i|)
        (fun i _ => abs_nonneg _) (mem_range.mpr hsmall)
      exact ((le_abs_self _).trans (he.trans (le_max_left H _))).trans
        (le_mul_of_one_le_right hC (Real.one_le_rpow (by exact_mod_cast hn) ha.le))
    have hm := ih (n/2) (by omega) (by omega)
    have hr : q * ((n/2:ℕ):ℝ)^a ≤ (n:ℝ)^a := by
      unfold q
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show 2*(n/2) ≤ n by omega)) ha.le
    have hx := hN n (by omega) (by omega)
    apply le_of_mul_le_mul_left _ hq₀
    linarith only [mul_le_mul_of_nonneg_left hx hq₀.le, mul_le_mul_of_nonneg_left hm hq₀.le,
      mul_le_mul_of_nonneg_left hr hC, mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (Nat.cast_nonneg n) a)]

theorem splitResidual_global_upper {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (h : ¬ bandSurplus (primeBandError K) a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → splitResidual K n ≤ C * (n:ℝ)^a :=
  band_dyadic_global_upper ha _ (splitResidual_dyadic_upper K ha.le ha' h)

theorem bandSurplus_of_unbounded_count {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (h : ∀ C : ℝ, 0 ≤ C → ∃ n : ℕ, 1 ≤ n ∧ C * (n:ℝ)^a < splitResidual K n) :
    bandSurplus (primeBandError K) a := by
  by_contra he
  obtain ⟨C,hC,hu⟩ := splitResidual_global_upper K ha ha' he
  obtain ⟨n,hn,hb⟩ := h C hC
  exact hb.not_ge (hu n hn)

end FormalDerivativeRiemann.Dedekind
