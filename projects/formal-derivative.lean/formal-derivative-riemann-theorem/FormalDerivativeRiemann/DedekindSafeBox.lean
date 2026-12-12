import FormalDerivativeRiemann.DedekindDilationBounds
import Mathlib.Analysis.Complex.AbsMax

/-!
# 把正则 ζ 的上界移到固定尺度可以安全作除法的边界
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem cauchyBox_mono {R T : ℝ} (h : R ≤ T) : cauchyBox R ⊆ cauchyBox T := by
  rintro z ⟨hx,hy,hy'⟩
  exact ⟨hx,by linarith,by linarith⟩

theorem regularZeta_frontier_bound {T B : ℝ}
    (h : ∀ w ∈ frontier (cauchyBox T), ‖regularZeta K w‖ ≤ B) :
    ∀ z ∈ cauchyBox T, ‖regularZeta K z‖ ≤ B := by
  have hc := cauchyBox_compact T
  have hd : DifferentiableOn ℂ (regularZeta K) (closure (cauchyBox T)) := by
    rw [hc.isClosed.closure_eq]
    intro w hw
    have hp : 0 < w.re := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) hw.1.1
    exact (regularZeta_analytic K w hp).differentiableAt.differentiableWithinAt
  intro z hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hc.isBounded hd.diffContOnCl h
    (subset_closure hz)

theorem dilationFactor_frontier {q : ℕ} (hq : 1 < q) {T : ℝ} (hT : 0 ≤ T)
    (hc : Real.cos (Real.log q * (T+1/4)) ≤ 0) {z : ℂ} (hz : z ∈ frontier (cauchyBox T)) :
    1/4 ≤ ‖dilationFactor q z‖ := by
  change z ∈ frontier (Set.Icc (1/4:ℝ) (9/4) ×ℂ Set.Icc (-(T+1/4)) (T+1/4)) at hz
  rw [frontier_reProdIm, frontier_Icc (show -(T+1/4) ≤ T+1/4 by linarith),
    frontier_Icc (show (1:ℝ)/4 ≤ 9/4 by norm_num)] at hz
  rcases hz with hz | hz
  · refine le_trans (by norm_num : (1:ℝ)/4 ≤ 1) (dilationFactor_horizontal hq ?_)
    have hh : z.im = -(T+1/4) ∨ z.im = T+1/4 := hz.2
    rcases hh with h | h
    · rwa [h, mul_neg, Real.cos_neg]
    · rwa [h]
  · exact dilationFactor_vertical hq hz.1

theorem exists_zetaScale_box {m : ℕ} (hm : 1 < m) {R : ℝ} (hR : 0 ≤ R) :
    ∃ T ∈ Set.Icc R (R + Real.pi / Real.log (↑(m ^ Module.finrank ℚ K : ℕ) : ℝ)),
      ∀ z ∈ frontier (cauchyBox T), 1/4 ≤ ‖zetaScale K m z‖ := by
  let q := m ^ Module.finrank ℚ K
  have hq : 1 < q := Nat.one_lt_pow Module.finrank_pos.ne' hm
  obtain ⟨Y,⟨hy,hy'⟩,hc⟩ := exists_dilation_height hq (R+1/4)
  change Y ≤ R+1/4 + Real.pi / Real.log (↑(m ^ Module.finrank ℚ K : ℕ) : ℝ) at hy'
  refine ⟨Y-1/4, ⟨by linarith,by linarith⟩, ?_⟩
  intro z hz
  have hd := dilationFactor_frontier hq (show 0 ≤ Y-1/4 by linarith)
    (by rwa [sub_add_cancel]) hz
  change 1/4 ≤ ‖(q:ℂ) ^ Module.finrank ℚ K * dilationFactor q z‖
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  exact hd.trans (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (by exact_mod_cast hq.le : (1:ℝ) ≤ q)))

end FormalDerivativeRiemann.Dedekind
