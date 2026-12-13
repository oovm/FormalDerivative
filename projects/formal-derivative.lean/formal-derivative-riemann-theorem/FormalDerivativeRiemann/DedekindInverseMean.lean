import FormalDerivativeRiemann.DedekindShiftedMean

/-!
# 任意数域的逆元部分和：无条件消去线性主项
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem shiftedInverse_nat_mean :
    Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, shiftedInverse K k) / (n:ℝ))
      atTop (𝓝 (dedekindZeta_residue K)) := by
  refine ((shiftedInverse_mean K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply,Nat.floor_natCast]
  rw [show Icc 1 n = Ioc 0 n from Icc_succ_left_eq_Ioc _ _,
    ← Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le n)]
  simp [shiftedInverse]

theorem inversePartial_mean :
    Tendsto (fun n : ℕ => inversePartial K n / (n:ℂ)) atTop (𝓝 0) := by
  have h := ((shiftedInverse_nat_mean K).sub (normCount_mean K)).ofReal
  rw [sub_self,ofReal_zero] at h
  refine h.congr fun n => ?_
  simp only [← sub_div,ofReal_div,ofReal_sub,ofReal_natCast,ofReal_sum,shiftedInverse_cast,
    normCount_real,sum_add_distrib,add_sub_cancel_left,inversePartial]

theorem inversePartial_mean_three_quarters {ρ : ℂ} (hr : ρ.re = 3/4)
    (hz : continuedZeta K ρ = 0) :
    Tendsto (fun n : ℕ => inversePartial K n / (n:ℂ)) atTop (𝓝 0) ∧
      ∀ C : ℝ, ∃ᶠ n : ℕ in atTop, C * (n:ℝ)^(5/8:ℝ) < ‖inversePartial K n‖ :=
  ⟨inversePartial_mean K,fun C => frequently_atTop.mpr (inversePartial_three_quarters K hr hz C)⟩

end FormalDerivativeRiemann.Dedekind
