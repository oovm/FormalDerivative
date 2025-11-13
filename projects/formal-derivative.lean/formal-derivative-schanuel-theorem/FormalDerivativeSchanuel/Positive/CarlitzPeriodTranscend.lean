import FormalDerivativeSchanuel.Positive.OmegaValueTranscend
import FormalDerivativeSchanuel.Positive.CarlitzPeriod

/-!
# Carlitz 周期在 `F₂(θ)` 上超越（25 号 · 第 4 步验收目标，q = 2）

在 ABP 提升判据下完成首个点值验收：

* `carlitzPeriod · Ω(θ) = θ²`（由 `π̃ = (u²Ω(θ))⁻¹` 与 `u = θ⁻¹`）；
* **反转技巧**：若 `p ∈ (F₂[θ])[Y]` 非零且 `p(π̃) = 0`，设 `m = deg p`，令
  `q = Σ_i C (p_i·(θ²)^i)·Y^{m-i}`。则 `q ≠ 0`（系数 `p_i(θ²)^i ≠ 0`），且
  `q(Ω(θ)) = Σ_i p_i(θ²)^iΩ(θ)^{m-i} = Ω(θ)^m·p(π̃) = 0`，
  与 `Ω(θ)` 在 `F₂[θ]` 上超越矛盾。
* 结论：`CarlitzPeriodTranscendental`（`π̃` 在 `F₂(θ)` 上超越，条件于 `ABPLifting`）。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter Polynomial
open scoped Topology WithZeroTopology

/-- **归一化一致性**：`π̃ · Ω(θ) = θ²`。 -/
theorem carlitzPeriod_mul_omegaAtTheta : carlitzPeriod * omegaAtTheta = thetaInf ^ 2 := by
  have h := carlitzPeriod_mul_omegaValue
  have hu : (uInf ^ 2 : KInf) ≠ 0 := uInf_sq_ne_zero
  have h' : carlitzPeriod * (uInf ^ 2 * omegaAtTheta) = 1 := by
    rwa [omegaValue] at h
  have h2 : (carlitzPeriod * omegaAtTheta) * uInf ^ 2 = 1 := by
    rw [← h']
    ring
  calc carlitzPeriod * omegaAtTheta
      = (carlitzPeriod * omegaAtTheta) * uInf ^ 2 * (uInf ^ 2)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hu, mul_one]
    _ = 1 * (uInf ^ 2)⁻¹ := by rw [h2]
    _ = (uInf ^ 2)⁻¹ := one_mul _
    _ = thetaInf ^ 2 := by
        rw [thetaInf, inv_pow]

/-- `θ²` 作为 `F₂[θ]` 的元素。 -/
noncomputable def thetaSqAdjoin : ↥(Algebra.adjoin (ZMod 2) {thetaInf}) :=
  ⟨thetaInf ^ 2, by
    have h : thetaInf ∈ Algebra.adjoin (ZMod 2) ({thetaInf} : Set KInf) :=
      Algebra.self_mem_adjoin_singleton (ZMod 2) thetaInf
    exact pow_mem h 2⟩

/-- `thetaSqAdjoin` 的值是 `θ²`。 -/
@[simp]
theorem thetaSqAdjoin_val :
    ((thetaSqAdjoin : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf) = thetaInf ^ 2 := rfl

/-- **`carlitzPeriod` 在 `F₂(θ)` 上超越**（条件于 ABP 提升判据）。 -/
theorem carlitzPeriod_transcendental_of_abp (hABP : ABPLifting) :
    CarlitzPeriodTranscendental := by
  unfold CarlitzPeriodTranscendental
  have htrans := omegaAtTheta_transcendental_of_abp hABP
  rw [transcendental_iff] at htrans ⊢
  intro p hzero
  by_contra hp0
  classical
  set m := p.natDegree with hm
  -- 反转多项式
  let q : Polynomial ↥(Algebra.adjoin (ZMod 2) {thetaInf}) :=
    ∑ i ∈ p.support,
      Polynomial.C (p.coeff i * thetaSqAdjoin ^ i) * Polynomial.X ^ (m - i)
  -- `q ≠ 0`：在 `m − i`（`i ∈ supp p`）处系数为 `p_i·(θ²)^i ≠ 0`
  have hqne : q ≠ 0 := by
    intro hq0
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hp0
    have hile : i ≤ m := by
      have := Polynomial.le_natDegree_of_mem_supp i hi
      omega
    have hcoeff : q.coeff (m - i) = p.coeff i * thetaSqAdjoin ^ i := by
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
    have hne : p.coeff i * thetaSqAdjoin ^ i ≠ 0 := by
      refine mul_ne_zero (Polynomial.mem_support_iff.mp hi) (pow_ne_zero i ?_)
      intro hc0
      have h : thetaInf ^ 2 = 0 := by
        have hv := congrArg (fun z : ↥(Algebra.adjoin (ZMod 2) {thetaInf}) => (z : KInf)) hc0
        simpa using hv
      exact pow_ne_zero 2 thetaInf_ne_zero h
    exact hne hcoeff.symm
  -- `q(Ω(θ)) = Ω(θ)^m·p(π̃) = 0`
  have hqzero : Polynomial.aeval omegaAtTheta q = 0 := by
    have hqexpand : Polynomial.aeval omegaAtTheta q
        = ∑ i ∈ p.support,
            ((p.coeff i * thetaSqAdjoin ^ i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
              * omegaAtTheta ^ (m - i) := by
      simp only [q]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      simp
    rw [hqexpand]
    -- 视 `π̃·Ω(θ) = θ²` 重写每一项
    have hc : ((thetaSqAdjoin : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
        = carlitzPeriod * omegaAtTheta := by
      rw [thetaSqAdjoin_val]
      exact carlitzPeriod_mul_omegaAtTheta.symm
    have hpi : (∑ i ∈ p.support,
        ((p.coeff i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
          * carlitzPeriod ^ i) = 0 := by
      have h := hzero
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h
      simpa using h
    calc ∑ i ∈ p.support,
          ((p.coeff i * thetaSqAdjoin ^ i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
            * omegaAtTheta ^ (m - i)
        = ∑ i ∈ p.support,
            (((p.coeff i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
              * carlitzPeriod ^ i) * omegaAtTheta ^ m := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hile : i ≤ m := by
            have := Polynomial.le_natDegree_of_mem_supp i hi
            omega
          have hΩ : omegaAtTheta ^ i * omegaAtTheta ^ (m - i) = omegaAtTheta ^ m := by
            rw [← pow_add, Nat.add_sub_cancel' hile]
          calc ((p.coeff i * thetaSqAdjoin ^ i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
                * omegaAtTheta ^ (m - i)
              = ((p.coeff i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
                  * ((thetaSqAdjoin : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf) ^ i
                  * omegaAtTheta ^ (m - i) := by
                rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
            _ = ((p.coeff i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
                  * (carlitzPeriod * omegaAtTheta) ^ i * omegaAtTheta ^ (m - i) := by rw [hc]
            _ = ((p.coeff i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
                  * (carlitzPeriod ^ i * omegaAtTheta ^ i) * omegaAtTheta ^ (m - i) := by
                rw [mul_pow]
            _ = ((p.coeff i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
                  * (carlitzPeriod ^ i * (omegaAtTheta ^ i * omegaAtTheta ^ (m - i))) := by
                ring
            _ = ((p.coeff i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
                  * (carlitzPeriod ^ i * omegaAtTheta ^ m) := by rw [hΩ]
            _ = (((p.coeff i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
                  * carlitzPeriod ^ i) * omegaAtTheta ^ m := by ring
      _ = (∑ i ∈ p.support,
            ((p.coeff i : ↥(Algebra.adjoin (ZMod 2) {thetaInf})) : KInf)
              * carlitzPeriod ^ i) * omegaAtTheta ^ m := by
          rw [Finset.sum_mul]
      _ = 0 := by rw [hpi, zero_mul]
  exact hqne (htrans q hqzero)

end Omega
end Positive
end FormalDerivativeSchanuel
