import FormalDerivativeRiemann.DedekindResidueBand
import Mathlib.Analysis.Complex.Liouville

/-!
# 在稍大的矩形上只估计函数本身，由柯西不等式控制一阶导数
-/

namespace FormalDerivativeRiemann.Dedekind

open Metric NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

def cauchyBox (T : ℝ) : Set ℂ :=
  {s | s.re ∈ Set.Icc (1/4 : ℝ) (9/4) ∧ s.im ∈ Set.Icc (-(T+1/4)) (T+1/4)}

theorem cauchyBox_compact (T : ℝ) : IsCompact (cauchyBox T) :=
  isCompact_Icc.reProdIm isCompact_Icc

theorem heightBox_disk {T : ℝ} {z : ℂ} (hz : z ∈ heightBox T) :
    closedBall z (1/4) ⊆ cauchyBox T := by
  intro w hw
  obtain ⟨⟨hr,hr'⟩,⟨hi,hi'⟩⟩ := hz
  have hd : ‖w-z‖ ≤ 1/4 := by rwa [mem_closedBall, dist_eq_norm] at hw
  have hx := (abs_re_le_norm (w-z)).trans hd
  have hy := (abs_im_le_norm (w-z)).trans hd
  rw [sub_re, abs_le] at hx
  rw [sub_im, abs_le] at hy
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem regularZeta_cauchyBox {T B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w ∈ cauchyBox T, ‖regularZeta K w‖ ≤ B) :
    ∀ z ∈ heightBox T, ‖regularZeta K z‖ ≤ 4 * B ∧ ‖deriv (regularZeta K) z‖ ≤ 4 * B := by
  intro z hz
  have hd : DifferentiableOn ℂ (regularZeta K) (cauchyBox T) := by
    intro w hw
    have hp : 0 < w.re := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) hw.1.1
    exact (regularZeta_analytic K w hp).differentiableAt.differentiableWithinAt
  have hb := heightBox_disk hz
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1/4) (hd.diffContOnCl_ball hb)
    (fun w hw => h w (hb (sphere_subset_closedBall hw)))
  have hv := h z (hb (mem_closedBall_self (by norm_num)))
  exact ⟨by linarith,by linarith⟩

theorem continuedZeta_band_of_value_bound {T B : ℝ} (hB : 0 < B)
    (h : ∀ w ∈ cauchyBox (2*T), ‖regularZeta K w‖ ≤ B)
    {s : ℂ} (hs : 1 - residueBandWidth K (4*B) ≤ s.re) (hi : |s.im| ≤ T) (hn : s ≠ 1) :
    continuedZeta K s ≠ 0 :=
  continuedZeta_band_of_bound K (by positivity) (regularZeta_cauchyBox K hB.le h) hs hi hn

end FormalDerivativeRiemann.Dedekind
