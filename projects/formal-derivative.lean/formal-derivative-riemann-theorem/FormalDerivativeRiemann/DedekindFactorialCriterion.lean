import FormalDerivativeRiemann.DedekindFactorialBalance

/-!
# 阶乘基准的独立误差与任意数域的加权净缺额
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem valueProduct_linear (N : ℕ) : valueProduct (X + 1) N = N.factorial := by
  induction N with
  | zero => simp [valueProduct]
  | succ n ih =>
    unfold valueProduct at ih ⊢
    rw [prod_range_succ,ih,Nat.factorial_succ,mul_comm]
    simp
    omega

theorem valuationWindow_linear (c : ℝ) (n : ℕ) :
    valuationWindow (X + 1) c n = factorialWindow c n := by
  have h : ∀ k : ℕ, (X + 1 : ℤ[X]).eval (k:ℤ) ≠ 0 := by
    intro k
    simp
    omega
  rw [valuationWindow_eq_product,sampleProduct_eq_valueProduct h,valueProduct_linear]
  rfl

def FactorialGain (P : ℤ[X]) (c g : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, missingWindow P c n - surplusWindow P c n ≤
    factorialWindow c n - (n.factorial:ℝ)/(c-1)^(n+1) + n.factorial/(c-1+g)^(n+1)

theorem valuationGain_iff_factorialGain {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P)
    (hn : ∀ k : ℕ, P.eval (k:ℤ) ≠ 0) {c : ℝ} (hc : 4 < c) (g : ℝ) :
    ValuationGain P c g ↔ FactorialGain P c g := by
  have hb := eventually_factorial_balance hm hi hn hc
  constructor
  · intro h
    filter_upwards [hb,h] with n h₁ h₂
    linarith only [h₁,h₂]
  · intro h
    filter_upwards [hb,h] with n h₁ h₂
    linarith only [h₁,h₂]

theorem exists_factorial_criterion (K : Type*) [Field K] [NumberField K] :
    ∃ P : ℤ[X], P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank ℚ K ∧
      (∀ k : ℕ, P.eval (k:ℤ) ≠ 0) ∧
      (∀ c : ℝ, 4 < c → ∀ᶠ n in atTop, primeWindowMoment K c n = polynomialWindow P c n) ∧
      ((∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0) ↔
        ∀ g : ℝ, 0 < g → g < 1/2 → ∃ᶠ c : ℕ in atTop, FactorialGain P c g) := by
  obtain ⟨P,hm,hi,hd,hn,hw,he⟩ := exists_nonvanishing_valuation_criterion K
  refine ⟨P,hm,hi,hd,hn,hw,he.trans ?_⟩
  have hc : ∀ᶠ c : ℕ in atTop, (4:ℝ) < c :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  constructor
  · intro h g hg hg'
    exact ((h g hg hg').and_eventually hc).mono fun _ ⟨hv,ht⟩ =>
      (valuationGain_iff_factorialGain hm hi hn ht g).mp hv
  · intro h g hg hg'
    exact ((h g hg hg').and_eventually hc).mono fun _ ⟨hv,ht⟩ =>
      (valuationGain_iff_factorialGain hm hi hn ht g).mpr hv

end FormalDerivativeRiemann.Dedekind
