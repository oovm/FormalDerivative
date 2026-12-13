import FormalDerivativeRiemann.DedekindWindowExcess

/-!
# 从素数窗口的双侧估计到整数乘积的双侧估计
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def gainScale (c g : ℝ) (n : ℕ) : ℝ :=
  (n.factorial:ℝ)/(c-1+g)^(n+1)

theorem gainScale_le_main {c g : ℝ} (hc : 1 < c) (hg : 0 ≤ g) (n : ℕ) :
    gainScale c g n ≤ gainScale c 0 n := by
  have hu : 0 < c-1 := by linarith
  unfold gainScale
  rw [add_zero]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hu.le (by linarith) _)

theorem valuationWindow_sandwich {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P)
    {c : ℕ} (hc : 12 ≤ c) {g h : ℝ} (hg : 0 < g) (hgh : g < h) (hh : h < 1/2)
    (hl : PolynomialGain P c h)
    (hu : ∀ᶠ n : ℕ in atTop, polynomialWindow P c n ≤ gainScale c 0 n + gainScale c h n) :
    ∀ᶠ n : ℕ in atTop,
      |valuationWindow P c n - gainScale c 0 n| ≤ gainScale c g n := by
  have hc' : (12:ℝ) ≤ c := by exact_mod_cast hc
  have hlow := valueGain_of_polynomialGain (by linarith : (4:ℝ) < c) hg hgh hh hl
  obtain ⟨D,hd,he⟩ := valuationWindow_error hm hi (c := c) (by omega)
  have hb : 0 < valueBase c := Real.exp_pos _
  have ht := extra_loss_budget (A := 2*D) hc' hg hgh hh
  filter_upwards [hlow,hu,he,ht] with n h₁ h₂ h₃ h₄
  have hv := (valueWindow_le P c n).trans h₂
  have hv' : valueWindow P c n ≤ 2 * gainScale c 0 n := by
    linarith only [hv,gainScale_le_main (by linarith : (1:ℝ) < c) (hg.trans hgh).le n]
  have hx := mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ D / valueBase c ^ n)
  have hl' := h₁.trans (valueWindow_le_valuationWindow P c n)
  rw [abs_le]
  simp only [gainScale,add_zero] at hv hx ⊢
  constructor
  · linarith only [hl']
  · rw [show 2*D/valueBase c ^ n = 2*(D/valueBase c ^ n) by ring] at h₄
    linarith only [hv,hx,h₃,h₄]

end FormalDerivativeRiemann.Dedekind
