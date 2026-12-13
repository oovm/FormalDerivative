import FormalDerivativeRiemann.DedekindFrobPrimeLiftChoice
import FormalDerivativeElementary.DispersedBoundaryLoss
import FormalDerivativeElementary.IntegerLogSeparation

/-! One mesh controls every trimmed prime sum and the total boundary loss at all translates. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

theorem liftPrimeScore_mem_of_spacing {ι : Type*} {P : Finset ℕ} {ω : ℕ → ℝ}
    {U D : ℝ} (hP : ∀ p ∈ P, 0 < p ∧ (p:ℝ) ≤ U)
    (hD : 0 ≤ D) (hw : ∀ p ∈ P, ω p ∈ Set.Icc (0:ℝ) D)
    (T : ℝ) (q : ℕ) (l r : ι → ℝ) (i : ι) (x : ℝ) (k : ℤ)
    (hwidth : U * (r i - l i) < 1) :
    liftPrimeScore P ω T q l r i x k ∈ Set.Icc (0:ℝ) D := by
  let S := P.filter fun p : ℕ => Real.log p - T + x ∈
    Set.Icc (l i + k*Real.log q) (r i + k*Real.log q)
  have he : liftPrimeScore P ω T q l r i x k = ∑ p ∈ S, ω p := by
    unfold S liftPrimeScore
    rw [sum_filter]
  have hsub : S ⊆ P := filter_subset _ _
  have hc : S.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro p hp z hz
    have ha := (mem_filter.mp hp).2
    have hb := (mem_filter.mp hz).2
    exact nat_log_close_eq (hP p (hsub hp)).1 (hP z (hsub hz)).1
      (hP p (hsub hp)).2 (hP z (hsub hz)).2 hwidth
      (abs_le.mpr ⟨by linarith only [ha.1,hb.2],by linarith only [ha.2,hb.1]⟩)
  rw [he]
  refine ⟨sum_nonneg fun p hp => (hw p (hsub hp)).1,?_⟩
  calc
    _ ≤ ∑ _p ∈ S, D := sum_le_sum fun p hp => (hw p (hsub hp)).2
    _ ≤ D := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_left hD (by exact_mod_cast hc)

theorem logMesh_score_and_boundary {P : Finset ℕ} {ω : ℕ → ℝ} {U D ε : ℝ} {q N : ℕ}
    (hP : ∀ p ∈ P, 0 < p ∧ (p:ℝ) ≤ U) (hD : 0 ≤ D)
    (hw : ∀ p ∈ P, ω p ∈ Set.Icc (0:ℝ) D) (hU : 0 ≤ U)
    (hN : 0 < N) (hq : 1 < q) (hε : 0 < ε)
    (hfit : (N:ℝ) * (P.card:ℝ)^2 * (6*ε) ≤ Real.log q/N/2)
    (htrim : 2*ε < Real.log q/N/2) (hsmall : U * (2*(Real.log q/N)) < 1) :
    ∃ c : ℕ → ℝ, dispersedMesh P (fun p : ℕ => Real.log p) N (Real.log q) ε c ∧
      (∀ i < N, ∀ T x : ℝ, ∀ k : ℤ, liftPrimeScore P ω T q (fun j => c j + ε)
        (fun j => c (j+1) - ε) i x k ∈ Set.Icc (0:ℝ) D) ∧
      (∀ A : Finset ℤ, ∀ x : ℝ,
        ∑ p ∈ boundaryHits P (fun p : ℕ => Real.log p) N c (Real.log q) ε A x, ω p ≤ A.card * D) := by
  have hl := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq)
  obtain ⟨c,hc⟩ := exists_dispersed_mesh P (fun p : ℕ => Real.log p) hN hl hε hfit
  refine ⟨c,hc,?_,?_⟩
  · intro i hi T x k
    refine liftPrimeScore_mem_of_spacing hP hD hw T q _ _ i x k ?_
    apply lt_of_le_of_lt _ hsmall
    exact mul_le_mul_of_nonneg_left (by linarith only [(hc.2.2.1 i hi).2,hε]) hU
  · intro A x
    apply hc.hit_weight _ A x ω hD (fun p hp => (hw p hp).2)
    intro p hp z hz h
    refine nat_log_close_eq (hP p hp).1 (hP z hz).1 (hP p hp).2 (hP z hz).2 ?_ h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [htrim,hε]) hU) hsmall

end FormalDerivativeRiemann.Dedekind
