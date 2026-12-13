import FormalDerivativeRiemann.DedekindFactorialAsymptotic

/-!
# 同权重下，无根素数与阶乘盈余的无条件补偿
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Topology

theorem gainScale_ratio_tendsto {c g h : ℝ} (hc : 1 < c) (hg : 0 ≤ g) (hgh : g < h) :
    Tendsto (fun n : ℕ => gainScale c h n / gainScale c g n) atTop (𝓝 0) := by
  have hv : 0 < c-1+g := by linarith
  have hw : 0 < c-1+h := by linarith
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hv.le hw.le)
    ((div_lt_one hw).mpr (by linarith))
  refine (ht.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun n => ?_)
  change ((c-1+g)/(c-1+h))^(n+1) = gainScale c h n / gainScale c g n
  rw [div_pow,gainScale,gainScale]
  field_simp

theorem factorial_net_inverse_center (K : Type*) [Field K] [NumberField K]
    {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P) (hn : ∀ k : ℕ, P.eval (k:ℤ) ≠ 0)
    (hw : ∀ c : ℝ, 4 < c → ∀ᶠ n in atTop, primeWindowMoment K c n = polynomialWindow P c n)
    {A : ℝ} (hA : 0 < A) :
    ∀ᶠ c : ℕ in atTop, Tendsto (fun n : ℕ =>
      (missingWindow P c n - surplusWindow P c n) / gainScale c (A/c) n) atTop (𝓝 0) := by
  have ha : 0 < 2*A := by positivity
  filter_upwards [valuationWindow_inverse_center K hm hi hw ha,
    factorialWindow_inverse_center ha, tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (4:ℝ))] with c hv hf hc
  have hp : 0 < (c:ℝ) := by linarith
  have hg : 0 < A/(c:ℝ) := by positivity
  have hh : A/(c:ℝ) < 2*A/c := (div_lt_div_of_pos_right (by linarith) hp)
  have ht := (gainScale_ratio_tendsto (by linarith : (1:ℝ) < c) hg.le hh).const_mul (2:ℝ)
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hv,hf,eventually_factorial_balance hm hi hn hc] with n hv' hf' hbal
  have hd : 0 < gainScale c (A/c) n := by
    have hu : 0 < (c:ℝ)-1+A/c := by linarith
    unfold gainScale
    positivity
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hd,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [abs_le] at hv' hf' ⊢
  constructor <;> linarith only [hv'.1,hv'.2,hf'.1,hf'.2,hbal]

theorem exists_factorial_compensation (K : Type*) [Field K] [NumberField K] :
    ∃ P : ℤ[X], P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank ℚ K ∧
      (∀ k : ℕ, P.eval (k:ℤ) ≠ 0) ∧
      (∀ A : ℝ, 0 < A → ∀ᶠ c : ℕ in atTop, Tendsto (fun n : ℕ =>
        (missingWindow P c n - surplusWindow P c n) / gainScale c (A/c) n) atTop (𝓝 0)) ∧
      ((∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0) ↔
        ∀ g : ℝ, 0 < g → g < 1/2 → ∃ᶠ c : ℕ in atTop, FactorialGain P c g) := by
  obtain ⟨P,hm,hi,hd,hn,hw,he⟩ := exists_factorial_criterion K
  exact ⟨P,hm,hi,hd,hn,fun _ hA => factorial_net_inverse_center K hm hi hn hw hA,he⟩

end FormalDerivativeRiemann.Dedekind
