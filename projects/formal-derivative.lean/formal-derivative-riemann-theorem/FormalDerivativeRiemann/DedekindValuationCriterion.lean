import FormalDerivativeRiemann.DedekindValuationError

/-!
# 整数取值按重数计的加性判据
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

def ValuationGain (P : ℤ[X]) (c g : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, (n.factorial:ℝ)/(c-1)^(n+1) - n.factorial/(c-1+g)^(n+1) ≤
    valuationWindow P c n

theorem valueGain_of_valuationGain {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P)
    {c : ℕ} (hc : 12 ≤ c) {g h : ℝ} (hg : 0 < g) (hgh : g < h) (hh : h < 1/2)
    (hv : ValuationGain P c h) : ValueGain P c g := by
  obtain ⟨A,ha,he⟩ := valuationWindow_error hm hi (c := c) (by omega)
  have hc' : (12:ℝ) ≤ c := by exact_mod_cast hc
  have hb : 0 < valueBase c := Real.exp_pos _
  have ht : 0 < (c:ℝ)-1+g := by linarith
  filter_upwards [hv,he,extra_loss_budget (A := A) hc' hg hgh hh] with n h₁ h₂ h₃
  by_cases hl : valueWindow P c n ≤ (n.factorial:ℝ)/((c:ℝ)-1)^(n+1)
  · have h₄ := mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ A / valueBase c ^ n)
    linarith only [h₁,h₂,h₃,h₄]
  · exact (sub_le_self _ (by positivity)).trans (le_of_not_ge hl)

theorem value_iff_valuation_gains {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P) :
    (∀ g : ℝ, 0 < g → g < 1/2 → ∃ᶠ c : ℕ in atTop, ValueGain P c g) ↔
    (∀ g : ℝ, 0 < g → g < 1/2 → ∃ᶠ c : ℕ in atTop, ValuationGain P c g) := by
  constructor
  · intro h g hg hg'
    exact (h g hg hg').mono fun c hc => hc.mono fun n hn =>
      hn.trans (valueWindow_le_valuationWindow P c n)
  · intro h g hg hg'
    obtain ⟨u,hgu,hu⟩ := exists_between hg'
    exact ((h u (hg.trans hgu) hu).and_eventually (eventually_ge_atTop 12)).mono
      fun _ ⟨hv,hc⟩ => valueGain_of_valuationGain hm hi hc hg hgu hu hv

theorem exists_integer_valuation_criterion (K : Type*) [Field K] [NumberField K] :
    ∃ P : ℤ[X], P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank ℚ K ∧
      (∀ c : ℝ, 4 < c → ∀ᶠ n in atTop, primeWindowMoment K c n = polynomialWindow P c n) ∧
      ((∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0) ↔
        ∀ g : ℝ, 0 < g → g < 1/2 → ∃ᶠ c : ℕ in atTop, ValuationGain P c g) := by
  obtain ⟨P,hm,hi,hd,hw,he⟩ := exists_integer_value_criterion K
  exact ⟨P,hm,hi,hd,hw,he.trans (value_iff_valuation_gains hm hi)⟩

end FormalDerivativeRiemann.Dedekind
