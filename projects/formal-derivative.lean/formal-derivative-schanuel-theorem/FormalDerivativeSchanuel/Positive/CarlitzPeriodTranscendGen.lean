import FormalDerivativeSchanuel.Positive.OmegaValueTranscendGen

/-!
# 一般有限域上 Carlitz 周期在 `F(θ)` 上超越（25 号 · 第 4 步验收目标）

在 ABP 提升判据下完成一般 `q = #F` 的首个点值验收：

* 归一化对象 `carlitzPeriodG = Ω(θ)⁻¹` 满足 `carlitzPeriodG · Ω(θ) = 1`；
* **反转技巧**：若 `p ∈ (F[θ])[Y]` 非零且 `p(π̃) = 0`，设 `m = deg p`，令
  `q = Σ_i C(p_i)·Y^{m-i}`。则 `q ≠ 0`，且 `q(Ω(θ)) = Ω(θ)^m·p(π̃) = 0`，
  与 `Ω(θ)` 在 `F[θ]` 上超越矛盾。
* 结论：`CarlitzPeriodTranscendentalGen`（`Ω(θ)⁻¹` 在 `F(θ)` 上超越，条件于
  `ABPLiftingG`）。对 `F = GaloisField p f` 即「所有素数幂 q 的 Carlitz 周期超越」。

这是 q=2 版 `Positive.CarlitzPeriodTranscend` 的一般化（一般 `q` 的未归一化周期
使反转因子退化为 `1`，论证更短）。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter Polynomial
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- **归一化一致性**：`carlitzPeriodG · Ω(θ) = 1`。 -/
theorem carlitzPeriodG_mul_omegaAtThetaG :
    carlitzPeriodG F * omegaAtThetaG F = 1 :=
  carlitzPeriodG_mul_omegaValueG F

/-- 子代数 `F[θ]` 中的单位元。 -/
noncomputable def oneAdjoinG : ↥(Algebra.adjoin F {thetaG F}) :=
  ⟨1, one_mem _⟩

/-- **`carlitzPeriodG` 在 `F(θ)` 上超越**（条件于 ABP 提升判据）。 -/
theorem carlitzPeriodG_transcendental_of_abpG (hABP : ABPLiftingG F) :
    CarlitzPeriodTranscendentalGen F := by
  unfold CarlitzPeriodTranscendentalGen
  have htrans := omegaAtThetaG_transcendental_of_abpG F hABP
  rw [transcendental_iff] at htrans ⊢
  intro p hzero
  by_contra hp0
  classical
  set m := p.natDegree with hm
  -- 反转多项式
  let q : Polynomial ↥(Algebra.adjoin F {thetaG F}) :=
    ∑ i ∈ p.support, Polynomial.C (p.coeff i * oneAdjoinG F ^ i) * Polynomial.X ^ (m - i)
  -- `q ≠ 0`：在 `m − i`（`i ∈ supp p`）处系数为 `p_i·1^i = p_i ≠ 0`
  have hqne : q ≠ 0 := by
    intro hq0
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hp0
    have hile : i ≤ m := by
      have := Polynomial.le_natDegree_of_mem_supp i hi
      omega
    have hcoeff : q.coeff (m - i) = p.coeff i * oneAdjoinG F ^ i := by
      simp only [q]
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single i]
      · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      · intro j hj hji
        rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        have hjle : j ≤ m := by
          have := Polynomial.le_natDegree_of_mem_supp j hj
          omega
        omega
      · intro hi'
        exact absurd hi hi'
    rw [hq0] at hcoeff
    have hone : ((oneAdjoinG F : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F) = 1 := rfl
    have hne : p.coeff i * oneAdjoinG F ^ i ≠ 0 := by
      refine mul_ne_zero (Polynomial.mem_support_iff.mp hi) (pow_ne_zero i ?_)
      intro hc0
      have h : (1 : LaurentSeries F) = 0 := by
        have hv := congrArg (fun z : ↥(Algebra.adjoin F {thetaG F}) => (z : LaurentSeries F)) hc0
        simpa [hone] using hv
      exact one_ne_zero h
    exact hne hcoeff.symm
  -- `q(Ω(θ)) = Ω(θ)^m·p(π̃) = 0`
  have hqzero : Polynomial.aeval (omegaAtThetaG F) q = 0 := by
    have hqexpand : Polynomial.aeval (omegaAtThetaG F) q
        = ∑ i ∈ p.support,
            ((p.coeff i * oneAdjoinG F ^ i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
              * (omegaAtThetaG F) ^ (m - i) := by
      simp only [q]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      simp
    rw [hqexpand]
    have hpi : (∑ i ∈ p.support,
        ((p.coeff i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
          * (carlitzPeriodG F) ^ i) = 0 := by
      have h := hzero
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h
      simpa using h
    have hc : ((oneAdjoinG F : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
        = carlitzPeriodG F * omegaAtThetaG F := by
      rw [show ((oneAdjoinG F : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F) = 1 from rfl,
        carlitzPeriodG_mul_omegaAtThetaG]
    calc ∑ i ∈ p.support,
          ((p.coeff i * oneAdjoinG F ^ i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
            * (omegaAtThetaG F) ^ (m - i)
        = ∑ i ∈ p.support,
            (((p.coeff i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
              * (carlitzPeriodG F) ^ i) * (omegaAtThetaG F) ^ m := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hile : i ≤ m := by
            have := Polynomial.le_natDegree_of_mem_supp i hi
            omega
          have hΩ : (omegaAtThetaG F) ^ i * (omegaAtThetaG F) ^ (m - i)
              = (omegaAtThetaG F) ^ m := by
            rw [← pow_add, Nat.add_sub_cancel' hile]
          calc ((p.coeff i * oneAdjoinG F ^ i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
                * (omegaAtThetaG F) ^ (m - i)
              = ((p.coeff i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
                  * ((oneAdjoinG F : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F) ^ i
                  * (omegaAtThetaG F) ^ (m - i) := by
                rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
            _ = ((p.coeff i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
                  * (carlitzPeriodG F * omegaAtThetaG F) ^ i
                  * (omegaAtThetaG F) ^ (m - i) := by rw [hc]
            _ = ((p.coeff i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
                  * ((carlitzPeriodG F) ^ i * (omegaAtThetaG F) ^ i)
                  * (omegaAtThetaG F) ^ (m - i) := by
                rw [mul_pow]
            _ = ((p.coeff i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
                  * ((carlitzPeriodG F) ^ i
                    * ((omegaAtThetaG F) ^ i * (omegaAtThetaG F) ^ (m - i))) := by
                ring
            _ = ((p.coeff i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
                  * ((carlitzPeriodG F) ^ i * (omegaAtThetaG F) ^ m) := by rw [hΩ]
            _ = (((p.coeff i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
                  * (carlitzPeriodG F) ^ i) * (omegaAtThetaG F) ^ m := by ring
      _ = (∑ i ∈ p.support,
            ((p.coeff i : ↥(Algebra.adjoin F {thetaG F})) : LaurentSeries F)
              * (carlitzPeriodG F) ^ i) * (omegaAtThetaG F) ^ m := by
          rw [Finset.sum_mul]
      _ = 0 := by rw [hpi, zero_mul]
  exact hqne (htrans q hqzero)

end OmegaGen
end Positive
end FormalDerivativeSchanuel
