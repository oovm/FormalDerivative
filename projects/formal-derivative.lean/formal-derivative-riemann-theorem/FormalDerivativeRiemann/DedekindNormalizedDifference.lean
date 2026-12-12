import FormalDerivativeRiemann.DedekindDifferenceBound

/-!
# 固定环带上的一致差分估计

同时控制参数和空间坐标。平移只改变第一坐标，参数在整个差分过程中固定。
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype R]

omit [NormedSpace ℝ E] in
theorem residueDiff_transport {A : Type*} [AddCommGroup A] (v : R → A) (w : R → E)
    (g : A → E) (hg : ∀ r x, g (v r + x) = w r + g x)
    (f : E → ℂ) (h : A → ℂ) (a : ℂ) (ha : ∀ x, h x = a * f (g x)) (k : ℕ) (x : A) :
    (residueDiff v)^[k] h x = a * (residueDiff w)^[k] f (g x) := by
  induction k generalizing x with
  | zero => exact ha x
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', residueDiff, residueDiff,
      Finset.mul_sum]
    exact sum_congr rfl fun r _ => by rw [ih, ih, hg, mul_sub]

theorem compact_tube_derivatives [ProperSpace E] {F : E × ℂ → ℂ}
    (hF : ∀ p : E × ℂ, p.1 ≠ 0 → ContDiffAt ℝ ∞ F p)
    (k : ℕ) {A : Set ℂ} (hA : IsCompact A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖x‖ = 1 → ∀ s ∈ A, ∀ p ∈ closedBall (x,s) (1/2 : ℝ),
      ContDiffAt ℝ ∞ F p ∧ ‖iteratedFDeriv ℝ k F p‖ ≤ C := by
  obtain ⟨B,hB⟩ := hA.isBounded.exists_norm_le
  let T := (closedBall (0 : E) 2 ∩ {y : E | 1/2 ≤ ‖y‖}) ×ˢ closedBall (0 : ℂ) (B + 1)
  have ht : IsCompact T :=
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)).prod
      (isCompact_closedBall _ _)
  have hd (p : E × ℂ) (hp : p ∈ T) : ContDiffAt ℝ ∞ F p := by
    apply hF
    have h : (1/2 : ℝ) ≤ ‖p.1‖ := hp.1.2
    intro he
    rw [he, norm_zero] at h
    norm_num at h
  have hc : ContinuousOn (iteratedFDeriv ℝ k F) T :=
    fun p hp => ((hd p hp).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := ht.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx s hs p hp
  rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hp
  have hm : p ∈ T := by
    have h₁ := abs_le.mp ((abs_norm_sub_norm_le p.1 x).trans (by
      simpa only [dist_eq_norm] using hp.1))
    have h₂ := abs_le.mp ((abs_norm_sub_norm_le p.2 s).trans (by
      simpa only [dist_eq_norm] using hp.2))
    exact ⟨⟨mem_closedBall_zero_iff.mpr (by linarith), by
      change (1/2 : ℝ) ≤ ‖p.1‖; linarith⟩, mem_closedBall_zero_iff.mpr (by linarith [hB s hs])⟩
  exact ⟨hd _ hm, (hC _ hm).trans (le_max_left _ _)⟩

noncomputable def scaledShift (v : R → E) (t : ℝ) (r : R) : E × ℂ := (t • v r, 0)

theorem normalized_difference_bound [ProperSpace E] {F : E × ℂ → ℂ}
    (hF : ∀ p : E × ℂ, p.1 ≠ 0 → ContDiffAt ℝ ∞ F p)
    (k : ℕ) {A : Set ℂ} (hA : IsCompact A) (v : R → E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → (k : ℝ) * (t * ∑ r, ‖v r‖) ≤ 1/2 →
      ∀ x : E, ‖x‖ = 1 → ∀ s ∈ A,
        ‖(residueDiff (scaledShift v t))^[k] F (x,s)‖ ≤ C * t^k := by
  obtain ⟨C,hC,h⟩ := compact_tube_derivatives hF k hA
  refine ⟨C * (∑ r, ‖v r‖)^k, by positivity, ?_⟩
  intro t ht hsmall x hx s hs
  have he : (∑ r, ‖scaledShift v t r‖) = t * ∑ r, ‖v r‖ := by
    simp [scaledShift, Prod.norm_def, norm_smul, abs_of_nonneg ht, Finset.mul_sum]
    exact sum_congr rfl fun r _ => max_eq_left (mul_nonneg ht (norm_nonneg _))
  have hsub := closedBall_subset_closedBall (x := (x,s)) hsmall
  have hv (r : R) : ‖scaledShift v t r‖ ≤ t * ∑ j, ‖v j‖ :=
    (single_le_sum (f := fun i => ‖scaledShift v t i‖) (fun _ _ => norm_nonneg _)
      (mem_univ r)).trans_eq he
  refine (residueDiff_iterate_bound (scaledShift v t) (x,s) (by positivity : 0 ≤ t * ∑ r, ‖v r‖)
    hv k (f := F) (C := C) (fun p hp => (h x hx s hs p (hsub hp)).1)
      (fun p hp => (h x hx s hs p (hsub hp)).2)).trans_eq ?_
  rw [he, mul_pow]
  ring

end FormalDerivativeRiemann.Dedekind
