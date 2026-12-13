import FormalDerivativeRiemann.DedekindValueTransfer

/-!
# 用同一多项式在连续整数上的实际整除读数检验右半平面
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem polynomial_iff_value_gains (P : ℤ[X]) :
    (∀ g : ℝ, 0 < g → g < 1/2 → ∃ᶠ c : ℕ in atTop, PolynomialGain P c g) ↔
    (∀ g : ℝ, 0 < g → g < 1/2 → ∃ᶠ c : ℕ in atTop, ValueGain P c g) := by
  constructor
  · intro h g hg hg'
    obtain ⟨u,hgu,hu⟩ := exists_between hg'
    have hc : ∀ᶠ c : ℕ in atTop, (4:ℝ) < c :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    exact ((h u (hg.trans hgu) hu).and_eventually hc).mono fun c ⟨h₁,h₂⟩ =>
      valueGain_of_polynomialGain h₂ hg hgu hu h₁
  · intro h g hg hg'
    exact (h g hg hg').mono fun _ hn => polynomialGain_of_valueGain hn

theorem exists_integer_value_criterion (K : Type*) [Field K] [NumberField K] :
    ∃ P : ℤ[X], P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank ℚ K ∧
      (∀ c : ℝ, 4 < c → ∀ᶠ n in atTop, primeWindowMoment K c n = polynomialWindow P c n) ∧
      ((∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0) ↔
        ∀ g : ℝ, 0 < g → g < 1/2 → ∃ᶠ c : ℕ in atTop, ValueGain P c g) := by
  obtain ⟨P,hm,hi,hd,hw,h⟩ := exists_fixed_polynomial_criterion K
  exact ⟨P,hm,hi,hd,hw,h.trans (polynomial_iff_value_gains P)⟩

end FormalDerivativeRiemann.Dedekind
