import FormalDerivativeRiemann.DedekindEdgeLeft

/-! A quadratic multiplier cancels the lost real part on the circle. The center of the disk is the full cofactor coefficient. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Metric
open scoped ComplexConjugate

theorem edge_circle_factor {r : ℝ} {z : ℂ} (hz : ‖z‖ = r) :
    ‖(r:ℂ)^2 + z^2‖ = 2*r*|z.re| := by
  have he : (r:ℂ)^2 + z^2 = z * (z + conj z) := by
    rw [mul_add,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,ofReal_pow]
    ring
  rw [he,norm_mul,hz,Complex.add_conj,norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

variable (K : Type*) [Field K] [NumberField K]

theorem edge_disk {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ (edgeValue K) (closedBall 0 r))
    {n : ℕ} (hn : 0 < n) {B : ℝ}
    (h : ∀ z : ℂ, ‖z‖ ≤ r →
      (n:ℝ)^z.re * (|z.re| * ‖edgeValue K z - edgeCut K n z‖) ≤ B) :
    r^2 * |blockCoefficient K n| ≤ 2*r*B := by
  let F := fun z : ℂ => ((r:ℂ)^2 + z^2) * (n:ℂ)^z * (edgeValue K z - edgeCut K n z)
  have hpow : Differentiable ℂ (fun z : ℂ => (n:ℂ)^z) :=
    differentiable_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))
  have hf : DifferentiableOn ℂ F (closedBall 0 r) :=
    (((differentiable_const _).add (differentiable_id.pow 2)).mul hpow).differentiableOn.mul
      (hd.sub (edgeCut_entire K hn).differentiableOn)
  have hb (z : ℂ) (hz : z ∈ frontier (ball (0:ℂ) r)) : ‖F z‖ ≤ 2*r*B := by
    have he : ‖z‖ = r := by simpa using (frontier_ball_subset_sphere hz)
    unfold F
    rw [norm_mul,norm_mul,edge_circle_factor he,
      Complex.norm_natCast_cpow_of_pos hn]
    linarith only [mul_le_mul_of_nonneg_left (h z he.le) (show 0 ≤ 2*r by positivity)]
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hf.diffContOnCl_ball (Set.Subset.refl _)) hb
    (subset_closure (mem_ball_self hr : (0:ℂ) ∈ ball 0 r))
  simpa [F,edgeCut_zero,edgeValue,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,
    abs_of_pos hr] using hm

theorem blockCoefficient_tendsto :
    Tendsto (blockCoefficient K) atTop (𝓝 0) := by
  obtain ⟨R,hR,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (edgeValue_analytic K).eventually_analyticAt
  let r := min R (1/2)
  have hr : 0 < r := lt_min hR (by norm_num)
  have hr' : r < 1 := (min_le_right R (1/2)).trans_lt (by norm_num)
  have hd : DifferentiableOn ℂ (edgeValue K) (closedBall 0 r) :=
    fun z hz => (h (closedBall_subset_closedBall (min_le_left _ _) hz)).differentiableAt.differentiableWithinAt
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [edge_uniform K hr' hd.continuousOn (show 0 < ε*r/36 by positivity),
    eventually_gt_atTop 0] with n hn hn'
  rw [Real.dist_eq,sub_zero]
  have hh := edge_disk K hr hd hn' hn
  apply lt_of_mul_lt_mul_left _ (sq_nonneg r)
  linarith only [hh,show 0 < ε*r^2 by positivity]

end FormalDerivativeRiemann.Dedekind
