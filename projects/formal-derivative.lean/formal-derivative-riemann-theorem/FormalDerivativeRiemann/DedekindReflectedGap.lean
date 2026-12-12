import FormalDerivativeRiemann.DedekindThreeRegular

/-!
# 零点到实部一的距离：三点不等式在镜像点上的应用
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem regular_zero_gap {T M : ℝ} (hM : 0 < M)
    (h : ∀ z ∈ heightBox (2*T), ‖regularZeta K z‖ ≤ M ∧ ‖deriv (regularZeta K) z‖ ≤ M)
    {ρ : ℂ} (hb : 1/2 ≤ ρ.re) (hlt : ρ.re < 1) (hi : |ρ.im| ≤ T)
    (hz : regularZeta K ρ = 0) :
    ‖ρ-1‖^5 ≤ 16 * M^8 * (1-ρ.re) := by
  let σ := 2 - ρ.re
  let z := ρ - (ρ.re : ℂ)
  have hs : 1 < σ := by unfold σ; linarith
  have hu : σ ≤ 2 := by unfold σ; linarith
  have hz0 : z.re = 0 := by simp [z]
  have hzi : z.im = ρ.im := by simp [z]
  have hT : 0 ≤ T := (abs_nonneg _).trans hi
  obtain ⟨hl,hr⟩ := abs_le.mp hi
  have hρ : ρ ∈ heightBox (2*T) := ⟨⟨hb, by linarith⟩, by constructor <;> linarith⟩
  have h₀ : (σ : ℂ) ∈ heightBox (2*T) := by
    simp only [heightBox, Set.mem_ofPred_eq, Set.mem_Icc, ofReal_re, ofReal_im]
    exact ⟨⟨by linarith,hu⟩,by constructor <;> linarith⟩
  have h₁ : (σ : ℂ)+z ∈ heightBox (2*T) := by
    simp only [heightBox, Set.mem_ofPred_eq, Set.mem_Icc, add_re, add_im, ofReal_re, ofReal_im, hz0, hzi]
    exact ⟨by constructor <;> linarith,by constructor <;> linarith⟩
  have h₂ : (σ : ℂ)+(z+z) ∈ heightBox (2*T) := by
    simp only [heightBox, Set.mem_ofPred_eq, Set.mem_Icc, add_re, add_im, ofReal_re, ofReal_im, hz0, hzi]
    exact ⟨by constructor <;> linarith,by constructor <;> linarith⟩
  have hd : 0 < 1 - ρ.re := sub_pos.mpr hlt
  have he : σ - 1 = 1 - ρ.re := by unfold σ; ring
  have hd₁ : ‖(σ : ℂ)+z-1‖ = ‖ρ-1‖ := (reflected_distances ρ).1
  have hd₂ : ‖ρ-1‖ ≤ ‖(σ : ℂ)+(z+z)-1‖ := (reflected_distances ρ).2.1
  have hd₃ : ‖(σ : ℂ)+z-ρ‖ = |2*(1-ρ.re)| := (reflected_distances ρ).2.2
  have hv := regularZeta_variation K (fun w hw => (h w hw).2) hρ h₁
  rw [hz,sub_zero,hd₃,abs_of_pos (by positivity)] at hv
  have hp := regular_three_lower K hs hz0
  rw [hd₁, he] at hp
  apply le_of_mul_le_mul_left _ (pow_pos hd 3)
  calc
    _ = (1-ρ.re)^3 * ‖ρ-1‖^4 * ‖ρ-1‖ := by ring
    _ ≤ (1-ρ.re)^3 * ‖ρ-1‖^4 * ‖(σ : ℂ)+(z+z)-1‖ :=
      mul_le_mul_of_nonneg_left hd₂ (by positivity)
    _ ≤ _ := hp
    _ ≤ M^3 * (M * (2*(1-ρ.re)))^4 * M := by
      have h₀' := (h _ h₀).1
      have h₂' := (h _ h₂).1
      gcongr
    _ = _ := by ring

theorem regular_zero_residue {T M : ℝ}
    (h : ∀ z ∈ heightBox (2*T), ‖regularZeta K z‖ ≤ M ∧ ‖deriv (regularZeta K) z‖ ≤ M)
    {ρ : ℂ} (hb : 1/2 ≤ ρ.re) (hlt : ρ.re < 1) (hi : |ρ.im| ≤ T)
    (hz : regularZeta K ρ = 0) :
    dedekindZeta_residue K ≤ M * ‖ρ-1‖ := by
  have hT := (abs_nonneg _).trans hi
  obtain ⟨hl,hu⟩ := abs_le.mp hi
  have hρ : ρ ∈ heightBox (2*T) := ⟨⟨hb, by linarith⟩, by constructor <;> linarith⟩
  have h₁ : (1 : ℂ) ∈ heightBox (2*T) := by
    simp only [heightBox, Set.mem_ofPred_eq, Set.mem_Icc, one_re, one_im]
    constructor <;> constructor <;> linarith
  have hv := regularZeta_variation K (fun w hw => (h w hw).2) hρ h₁
  rw [hz, sub_zero, regularZeta_one, norm_real,
    Real.norm_of_nonneg (dedekindZeta_residue_pos K).le, norm_sub_rev] at hv
  exact hv

theorem continuedZeta_zero_distance {T M : ℝ} (hM : 0 < M)
    (h : ∀ z ∈ heightBox (2*T), ‖regularZeta K z‖ ≤ M ∧ ‖deriv (regularZeta K) z‖ ≤ M)
    {ρ : ℂ} (hb : 1/2 ≤ ρ.re) (hlt : ρ.re < 1) (hi : |ρ.im| ≤ T)
    (hz : continuedZeta K ρ = 0) :
    (dedekindZeta_residue K)^5 / (16*M^13) ≤ 1-ρ.re := by
  have hn : ρ ≠ 1 := by rintro rfl; simp at hlt
  have hr : regularZeta K ρ = 0 := by rw [(regularZeta_near K hn).eq_of_nhds, hz, mul_zero]
  rw [div_le_iff₀ (by positivity : 0 < 16*M^13)]
  calc
    _ ≤ (M * ‖ρ-1‖)^5 := pow_le_pow_left₀ (dedekindZeta_residue_pos K).le
      (regular_zero_residue K h hb hlt hi hr) 5
    _ = M^5 * ‖ρ-1‖^5 := mul_pow _ _ _
    _ ≤ M^5 * (16*M^8*(1-ρ.re)) := mul_le_mul_of_nonneg_left
      (regular_zero_gap K hM h hb hlt hi hr) (by positivity)
    _ = _ := by ring

end FormalDerivativeRiemann.Dedekind
