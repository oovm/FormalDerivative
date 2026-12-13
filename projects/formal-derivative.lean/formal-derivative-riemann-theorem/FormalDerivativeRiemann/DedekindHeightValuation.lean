import FormalDerivativeRiemann.DedekindHeightDisk

/-!
# 单个中心上由有限高度证书给出的双侧估计
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem valuationWindow_of_height (K : Type*) [Field K] [NumberField K]
    {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P)
    (hw : ∀ c : ℝ, 4 < c → ∀ᶠ n in atTop, primeWindowMoment K c n = polynomialWindow P c n)
    {c : ℕ} (hc : 12 ≤ c) {T g : ℝ} (ht : 0 ≤ T) (hg : 0 < g)
    (hd : 4*g ≤ boxWidth K T) (hT : 2*c*(4*g) ≤ T^2) :
    ∀ᶠ n : ℕ in atTop,
      |valuationWindow P c n - gainScale c 0 n| ≤ gainScale c (2*g) n := by
  have h₄ : (4:ℝ) < c := by exact_mod_cast (by omega : 4 < c)
  have hh := hd.trans (boxWidth_le_half K T)
  have h₁ : (1:ℝ) < c := by linarith
  have hdisk := regular_disk_of_boxWidth K ht h₁ (by positivity : 0 < 4*g) hd hT
  have h₂ : 0 < (c:ℝ)-1+4*g := by linarith
  have h₃ : (c:ℝ)-1+4*g < c := by linarith
  obtain ⟨B,hB⟩ := momentDeficit_of_regular_disk K h₁ h₂ h₃ hdisk
  have hl := primeWindow_lower_of_moment_bound K h₄ (by linarith : 1/2 < 1-3*g)
    (by linarith) (by linarith : (c:ℝ)-(1-3*g) < c-1+4*g) hB
  have hu := primeWindow_upper_of_regular_disk K h₁ (by linarith : 0 < (c:ℝ)-1+3*g)
    (by linarith) h₃ hdisk
  apply valuationWindow_sandwich hm hi hc (by positivity : 0 < 2*g)
    (by linarith : 2*g < 3*g) (by linarith)
  · filter_upwards [hl,hw c h₄] with n hl' he
    rwa [he,show (c:ℝ)-(1-3*g) = c-1+3*g by ring] at hl'
  · filter_upwards [hu,hw c h₄] with n hu' he
    simpa only [gainScale,add_zero,he] using hu'

theorem factorialWindow_of_height {c : ℕ} (hc : 12 ≤ c) {T g : ℝ}
    (ht : 0 ≤ T) (hg : 0 < g) (hd : 4*g ≤ boxWidth ℚ T) (hT : 2*c*(4*g) ≤ T^2) :
    ∀ᶠ n : ℕ in atTop,
      |factorialWindow c n - gainScale c 0 n| ≤ gainScale c (2*g) n := by
  obtain ⟨P,hm,hi,hd',hw,_⟩ := exists_fixed_polynomial_criterion ℚ
  have he := monic_linear_translate hm (by simpa using hd')
  let a := 1 - P.coeff 0
  have hm' : (taylor a P).Monic := (leadingCoeff_taylor a P).trans hm
  have hi' : Irreducible (taylor a P) := hi.map (taylorEquiv a)
  have hv := valuationWindow_of_height ℚ hm' hi'
    (fun c hc => by simpa only [polynomialWindow_taylor] using hw c hc) hc ht hg hd hT
  simpa only [a,he,valuationWindow_linear] using hv

end FormalDerivativeRiemann.Dedekind
