import FormalDerivativeRiemann.DedekindDegreeOneSum

/-! On the same half-open interval split the formal logarithmic derivative
of ideal counts into degree-one primes and the whole composite-norm mass.
All prime powers and all higher residue degrees share one square-root bound. -/

namespace FormalDerivativeRiemann.Dedekind
open NumberField Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {b X : ℝ}

noncomputable def normInterval (b X : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Real.exp X⌋₊).filter fun n => X-b ≤ Real.log n ∧ Real.log n < X

theorem mem_normInterval {n : ℕ} :
    n ∈ normInterval b X ↔ 1 ≤ n ∧ X-b ≤ Real.log n ∧ Real.log n < X := by
  rw [normInterval,mem_filter,mem_Icc]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨hn,hl,hu⟩ => ⟨⟨hn,?_⟩,hl,hu⟩⟩
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  exact Nat.le_floor ((Real.log_lt_iff_lt_exp hp).mp hu).le

theorem normInterval_primes (b X : ℝ) :
    (normInterval b X).filter Nat.Prime = linearIntervalPrimes b X := by
  ext n
  rw [mem_filter,mem_normInterval,mem_linearIntervalPrimes]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.one_le,h.2⟩,h.1⟩⟩

variable (K : Type*) [Field K] [NumberField K]

noncomputable def mangoldtSum (b X : ℝ) : ℝ :=
  ∑ n ∈ normInterval b X, ‖normMangoldt K n‖ / n

theorem mangoldtSum_split (b X : ℝ) :
    mangoldtSum K b X = degreeOneSum K b X +
      ∑ n ∈ normInterval b X, compositeMass K n / n := by
  rw [mangoldtSum,degreeOneSum,← normInterval_primes,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n.Prime
  · simp [h,compositeMass,normMangoldt_at_prime K h]
  · simp [h,compositeMass]

theorem mangoldtSum_sqrt_error :
    ∃ C : ℝ, 0 < C ∧ ∀ b X : ℝ, 0 ≤ mangoldtSum K b X - degreeOneSum K b X ∧
      mangoldtSum K b X - degreeOneSum K b X ≤ C * Real.exp (b-X/2) := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let C := (Module.finrank ℚ K : ℝ) * |c| + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun b X => ?_⟩
  rw [mangoldtSum_split,add_sub_cancel_left]
  refine ⟨sum_nonneg (fun n _ => div_nonneg (compositeMass_nonneg K n) (Nat.cast_nonneg _)),?_⟩
  let N := ⌊Real.exp X⌋₊
  have hs : Real.sqrt N ≤ Real.exp (X/2) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,add_halves]
    exact Nat.floor_le (Real.exp_pos _).le
  have hm : (∑ n ∈ normInterval b X, compositeMass K n) ≤ C * Real.exp (X/2) := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun n _ _ => compositeMass_nonneg K n)).trans ((compositeMass_sum_le K N).trans ?_)
    refine (mul_le_mul_of_nonneg_left (hc _) (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hs hC.le)
    exact (mul_le_mul_of_nonneg_left (le_abs_self c) (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)
  calc
    _ ≤ ∑ n ∈ normInterval b X, compositeMass K n * Real.exp (b-X) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn',hl,_⟩ := mem_normInterval.mp hn
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (compositeMass_nonneg K n)
      have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
      rw [← Real.exp_log hp,← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ C * Real.exp (X/2) * Real.exp (b-X) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring

end FormalDerivativeRiemann.Dedekind
