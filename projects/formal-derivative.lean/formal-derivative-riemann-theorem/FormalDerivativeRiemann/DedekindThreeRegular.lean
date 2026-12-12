import FormalDerivativeRiemann.DedekindThreeUniform

/-!
# 三点不等式消去分母，在候选零点的镜像上保留到 1 的距离
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem regularZeta_norm_right {s : ℂ} (hs : 1 < s.re) :
    ‖regularZeta K s‖ = ‖s-1‖ * ‖dedekindZeta K s‖ := by
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [(regularZeta_near K hn).eq_of_nhds, continuedZeta_eq_series K hs, norm_mul]

theorem regular_three_lower {σ : ℝ} (hs : 1 < σ) {z : ℂ} (hz : z.re = 0) :
    (σ-1)^3 * ‖(σ : ℂ)+z-1‖^4 * ‖(σ : ℂ)+(z+z)-1‖ ≤
      ‖regularZeta K σ‖^3 * ‖regularZeta K (σ+z)‖^4 * ‖regularZeta K (σ+(z+z))‖ := by
  have h₁ : 1 < ((σ : ℂ)+z).re := by simpa [hz]
  have h₂ : 1 < ((σ : ℂ)+(z+z)).re := by simpa [hz]
  have h₀ : ‖(σ : ℂ)-1‖ = σ-1 := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.le)]
  rw [regularZeta_norm_right K (s := σ) hs, regularZeta_norm_right K h₁,
    regularZeta_norm_right K h₂, h₀]
  refine (le_mul_of_one_le_right (by
    have : 0 ≤ σ-1 := by linarith
    positivity)
    (one_le_threeProd K hz hs)).trans (le_of_eq ?_)
  unfold threeProd
  ring

theorem reflected_distances (ρ : ℂ) :
    let σ : ℝ := 2 - ρ.re
    let z := ρ - (ρ.re : ℂ)
    ‖(σ : ℂ)+z-1‖ = ‖ρ-1‖ ∧ ‖ρ-1‖ ≤ ‖(σ : ℂ)+(z+z)-1‖ ∧
      ‖(σ : ℂ)+z-ρ‖ = |2 * (1-ρ.re)| := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im]
    ring
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im]
    nlinarith [sq_nonneg ρ.im]
  · rw [show ((2-ρ.re : ℝ) : ℂ) + (ρ - (ρ.re : ℂ)) - ρ = ((2*(1-ρ.re) : ℝ) : ℂ) by
      push_cast; ring, norm_real, Real.norm_eq_abs]

end FormalDerivativeRiemann.Dedekind
