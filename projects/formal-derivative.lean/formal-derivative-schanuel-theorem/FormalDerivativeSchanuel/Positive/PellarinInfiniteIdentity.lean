import FormalDerivativeSchanuel.Positive.PellarinFormalEval

/-!
# Pellarin 轨道展开的无穷形式

有限轨道恒等式由 `PellarinFormalEval.eval_iterate_eq_pellarin_range_sum` 给出。
本模块单独组装极限：固定系数的有限和收敛到完整插值级数，余项趋于零，
因此非零归一化关系的求值等于固定系数乘以 `pellarinLInf`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace FormalDerivativeSchanuel
namespace Positive
namespace PellarinInfiniteIdentity

open Filter
open FormalDerivativeSchanuel.Kubota
open CarlitzCoeffTwist
open PellarinKubotaInstance
open PellarinFormalEval

variable (F : Type*) [Field F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Ubar" => CoeffAlgebraicClosure F
local notation "Kt" => ClosedFunctionField F

/-- 常量分解为收敛列与趋零余项时的极限唯一性。 -/
theorem eq_of_tendsto_add_zero {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] {x a : G} {u r : ℕ → G}
    (hfin : ∀ k, x = u k + r k)
    (hu : Tendsto u atTop (nhds a)) (hr : Tendsto r atTop (nhds 0)) : x = a := by
  have hlim : Tendsto (fun _ : ℕ => x) atTop (nhds a) := by
    have h := hu.add hr
    simp only [add_zero] at h
    exact h.congr (fun k => (hfin k).symm)
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- **Pellarin 式 (8) 的无穷形式**。 -/
theorem eval_c_eq_sum_mul_pellarinLInf
    (c : Kt) (hc : c ≠ 0) (d β : ι → Ubar)
    (hd : ∀ i, coeffRootEquiv F p f (d i) = d i)
    (heq : c = (RatFunc.X - algebraMap Ubar Kt (thetaClosed F)) *
        ratFuncRootEquiv F p f c -
      (RatFunc.X - algebraMap Ubar Kt (thetaClosed F)) *
        ∑ i, algebraMap Ubar Kt (d i) *
          ratFuncRootEquiv F p f (algebraMap Ubar Kt (β i)))
    (hsum : ∀ i, Summable (PellarinDiff.term (p ^ f)
      (HahnSeries.C (thetaClosed F)) (tFormal (U := Ubar)) (HahnSeries.C (β i)))) :
    ratFuncEvalFormal c =
      ∑ i, HahnSeries.C (d i) *
        PellarinInfinity.pellarinLInf (p ^ f) (thetaClosed F) (β i) := by
  let R : ℕ → LaurentSeries Ubar := fun k =>
    ratFuncEvalFormal ((PellarinClosedOrbit.phi F p f)^[k] c) /
      PellarinForward.denom (tFormal (U := Ubar))
        (fun h => HahnSeries.C (thetaClosed F ^ p ^ (f * h))) k
  have hR : Tendsto R atTop (nhds 0) := orbit_remainder_tendsto_zero F p f c hc
  have hfin (k : ℕ) : ratFuncEvalFormal c =
      (∑ i, HahnSeries.C (d i) *
        ∑ h ∈ Finset.range k,
          PellarinDiff.term (p ^ f) (HahnSeries.C (thetaClosed F))
            (tFormal (U := Ubar)) (HahnSeries.C (β i)) h) + R k :=
    eval_iterate_eq_pellarin_range_sum F p f c d β hd heq k
  have hpartial := tendsto_weighted_pellarin_range_sum F p f d β hsum
  have heq_const : ratFuncEvalFormal c =
      ∑ i, HahnSeries.C (d i) *
        ∑' h, PellarinDiff.term (p ^ f) (HahnSeries.C (thetaClosed F))
          (tFormal (U := Ubar)) (HahnSeries.C (β i)) h :=
    eq_of_tendsto_add_zero hfin hpartial hR
  have hL (i : ι) : ∑' h, PellarinDiff.term (p ^ f)
      (HahnSeries.C (thetaClosed F)) (tFormal (U := Ubar)) (HahnSeries.C (β i)) h =
      PellarinInfinity.pellarinLInf (p ^ f) (thetaClosed F) (β i) :=
    tsum_diff_term_eq_pellarinLInf (p ^ f) (thetaClosed F) (β i)
  calc
    ratFuncEvalFormal c = ∑ i, HahnSeries.C (d i) *
        ∑' h, PellarinDiff.term (p ^ f) (HahnSeries.C (thetaClosed F))
          (tFormal (U := Ubar)) (HahnSeries.C (β i)) h := heq_const
    _ = ∑ i, HahnSeries.C (d i) *
        PellarinInfinity.pellarinLInf (p ^ f) (thetaClosed F) (β i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hL i]

end PellarinInfiniteIdentity
end Positive
end FormalDerivativeSchanuel
