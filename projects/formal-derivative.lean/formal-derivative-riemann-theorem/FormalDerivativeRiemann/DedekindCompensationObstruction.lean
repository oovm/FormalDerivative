import FormalDerivativeRiemann.DedekindFactorialCompensation

/-!
# 同一数域、同一多项式：任意 A/c 补偿仍允许固定增量失败
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Topology

theorem factorialGain_zero_obstruction (K : Type*) [Field K] [NumberField K]
    {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P) (hn : ∀ k : ℕ, P.eval (k:ℤ) ≠ 0)
    (hw : ∀ c : ℝ, 4 < c → ∀ᶠ n in atTop, primeWindowMoment K c n = polynomialWindow P c n)
    {g : ℝ} (hg : 0 < g) (hg' : g < 1/2)
    {ρ : ℂ} (hr : 1-g < ρ.re) (hne : ρ ≠ 1) (hz : continuedZeta K ρ = 0) :
    ∀ᶠ c : ℕ in atTop, ¬ FactorialGain P c g := by
  obtain ⟨h,hh,hg₁⟩ := exists_between (show max 0 (1-ρ.re) < g by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨hh₁,hh₂⟩ := max_lt_iff.mp hh
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  filter_upwards [eventually_ge_atTop 12,tableGain_zero_obstruction b
    (by linarith : h ≤ 1) (by linarith : 1-h < ρ.re) hne hz] with c hc ht
  have hc' : (4:ℝ) < c := by exact_mod_cast (by omega : 4 < c)
  intro hF
  have hv := (valuationGain_iff_factorialGain hm hi hn hc' g).mpr hF
  have hp := polynomialGain_of_valueGain (valueGain_of_valuationGain hm hi hc hh₁ hg₁ hg' hv)
  apply ht
  filter_upwards [hw c hc',hp] with n he hl
  rwa [← primeWindowMoment_eq_table b,he]

theorem compensation_three_quarters (K : Type*) [Field K] [NumberField K]
    {ρ : ℂ} (hr : ρ.re = 3/4) (hz : continuedZeta K ρ = 0) :
    ∃ P : ℤ[X], P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank ℚ K ∧
      (∀ k : ℕ, P.eval (k:ℤ) ≠ 0) ∧
      ∀ A : ℝ, 0 < A → ∀ᶠ c : ℕ in atTop,
        Tendsto (fun n : ℕ => (missingWindow P c n - surplusWindow P c n) /
          gainScale c (A/c) n) atTop (𝓝 0) ∧ ¬ FactorialGain P c (3/8) := by
  obtain ⟨P,hm,hi,hd,hn,hw,_⟩ := exists_factorial_criterion K
  have hne : ρ ≠ 1 := by rintro rfl; norm_num at hr
  refine ⟨P,hm,hi,hd,hn,fun A hA => ?_⟩
  exact (factorial_net_inverse_center K hm hi hn hw hA).and
    (factorialGain_zero_obstruction K hm hi hn hw (by norm_num : (0:ℝ) < 3/8)
      (by norm_num) (by linarith) hne hz)

end FormalDerivativeRiemann.Dedekind
