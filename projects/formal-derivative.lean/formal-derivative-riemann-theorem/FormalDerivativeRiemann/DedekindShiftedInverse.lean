import FormalDerivativeRiemann.DedekindInverseObstruction

/-!
# 用理想计数平移卷积逆，得到非负的 Tauber 系数
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem normInverse_real (n : ℕ) : ((normInverse K n).re : ℂ) = normInverse K n := by
  let B : ArithmeticFunction ℂ :=
    ⟨fun j => starRingEnd ℂ (normInverse K j),by simp⟩
  have h : normCount K * B = 1 := by
    ext j
    have e := congrArg (fun f : ArithmeticFunction ℂ => starRingEnd ℂ (f j))
      (normCount_inverse K).1
    have hA (k : ℕ) : starRingEnd ℂ (normCount K k) = normCount K k := by
      rw [← normCount_real K k,Complex.conj_ofReal]
    simp only [ArithmeticFunction.mul_apply,map_sum,map_mul,hA] at e
    rw [ArithmeticFunction.mul_apply]
    refine e.trans ?_
    by_cases hj : j = 1 <;> simp [hj]
  have hB : B = normInverse K := by
    calc
      B = 1 * B := (one_mul _).symm
      _ = (normInverse K * normCount K) * B := by rw [(normCount_inverse K).2]
      _ = _ := by rw [mul_assoc,h,mul_one]
  have hconj : starRingEnd ℂ (normInverse K n) = normInverse K n :=
    congrArg (fun f : ArithmeticFunction ℂ => f n) hB
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hconj
  rw [hr,ofReal_re]

noncomputable def shiftedInverse (n : ℕ) : ℝ := ‖normCount K n‖ + (normInverse K n).re

theorem shiftedInverse_cast (n : ℕ) :
    (shiftedInverse K n : ℂ) = normCount K n + normInverse K n := by
  rw [shiftedInverse,ofReal_add,normCount_real,normInverse_real]

theorem shiftedInverse_bounds (n : ℕ) :
    0 ≤ shiftedInverse K n ∧ shiftedInverse K n ≤ 2 * ‖normCount K n‖ := by
  have h := abs_le.mp ((abs_re_le_norm (normInverse K n)).trans (normInverse_le_normCount K n))
  unfold shiftedInverse
  constructor <;> linarith

theorem shiftedInverse_range_bound :
    ∃ C : ℝ, ∀ N : ℕ, ∑ i ∈ range N, shiftedInverse K i ≤ C * N := by
  obtain ⟨C,hC⟩ := (normCount_mean K).bddAbove_range
  refine ⟨2*C,fun N => ?_⟩
  by_cases hn : N = 0
  · simp [hn]
  have h : (∑ i ∈ Icc 1 N, ‖normCount K i‖) / (N:ℝ) ≤ C :=
    hC (Set.mem_range_self N)
  have hu : (∑ i ∈ range N, ‖normCount K i‖) ≤ ∑ i ∈ Icc 1 N, ‖normCount K i‖ := by
    rw [show Icc 1 N = Ioc 0 N from Icc_succ_left_eq_Ioc _ _]
    have he := Finset.sum_Ioc_add_eq_sum_Icc (f := fun i => ‖normCount K i‖) (Nat.zero_le N)
    simp only [ArithmeticFunction.map_zero,norm_zero,add_zero] at he
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_Icc.mpr ⟨Nat.zero_le _,(mem_range.mp hi).le⟩) (fun _ _ _ => norm_nonneg _)
  refine (sum_le_sum fun i _ => (shiftedInverse_bounds K i).2).trans ?_
  rw [← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu.trans ((div_le_iff₀ (by positivity)).mp h)) (by norm_num)

end FormalDerivativeRiemann.Dedekind
