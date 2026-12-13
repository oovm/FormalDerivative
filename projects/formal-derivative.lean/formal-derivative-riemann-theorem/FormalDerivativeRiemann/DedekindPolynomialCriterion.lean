import FormalDerivativeRiemann.DedekindPolynomialWindow

/-!
# 同一首一不可约整系数多项式的根数判据
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

def PolynomialGain (P : ℤ[X]) (c g : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, (n.factorial:ℝ)/(c-1)^(n+1) - n.factorial/(c-1+g)^(n+1) ≤
    polynomialWindow P c n

variable {K : Type*} [Field K] [NumberField K]

theorem tableGain_iff_polynomialGain {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K))
    (θ : 𝓞 K) (he : 0 < θ.exponent) {c : ℝ} (hc : 4 < c) (g : ℝ) :
    TableGain b c g ↔ PolynomialGain (minpoly ℤ θ) c g := by
  have heq := eventually_primeWindow_eq_polynomial θ he hc
  constructor
  · intro h
    filter_upwards [h,heq] with n hn hn'
    rwa [← hn',primeWindowMoment_eq_table b]
  · intro h
    filter_upwards [h,heq] with n hn hn'
    rwa [← primeWindowMoment_eq_table b,hn']

theorem right_half_iff_polynomial_gains (θ : 𝓞 K) (he : 0 < θ.exponent) :
    (∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0) ↔
    ∀ g : ℝ, 0 < g → g < 1/2 → ∃ᶠ c : ℕ in atTop, PolynomialGain (minpoly ℤ θ) c g := by
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  rw [right_half_iff_fixed_table_gains b]
  have hc : ∀ᶠ c : ℕ in atTop, (4:ℝ) < c :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  constructor
  · intro h g hg hg'
    exact ((h g hg hg').and_eventually hc).mono fun c ⟨h₁,h₂⟩ =>
      (tableGain_iff_polynomialGain b θ he h₂ g).mp h₁
  · intro h g hg hg'
    exact ((h g hg hg').and_eventually hc).mono fun c ⟨h₁,h₂⟩ =>
      (tableGain_iff_polynomialGain b θ he h₂ g).mpr h₁

theorem exists_fixed_polynomial_criterion (K : Type*) [Field K] [NumberField K] :
    ∃ P : ℤ[X], P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank ℚ K ∧
      (∀ c : ℝ, 4 < c → ∀ᶠ n in atTop, primeWindowMoment K c n = polynomialWindow P c n) ∧
      ((∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0) ↔
        ∀ g : ℝ, 0 < g → g < 1/2 → ∃ᶠ c : ℕ in atTop, PolynomialGain P c g) := by
  obtain ⟨θ,hm,hi,hd,he⟩ := exists_primitive_polynomial K
  exact ⟨minpoly ℤ θ,hm,hi,hd,fun _ hc => eventually_primeWindow_eq_polynomial θ he hc,
    right_half_iff_polynomial_gains θ he⟩

end FormalDerivativeRiemann.Dedekind
