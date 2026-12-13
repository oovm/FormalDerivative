import FormalDerivativeRiemann.DedekindMovingCeiling

/-!
# 同一增长高度下的净缺额、固定增量与反事实检验
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Topology
variable (K : Type*) [Field K] [NumberField K]

theorem factorial_net_moving_height {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P)
    (hn : ∀ k : ℕ, P.eval (k:ℤ) ≠ 0)
    (hw : ∀ c : ℝ, 4 < c → ∀ᶠ n in atTop, primeWindowMoment K c n = polynomialWindow P c n) :
    ∀ᶠ c : ℕ in atTop, Tendsto (fun n : ℕ =>
      (missingWindow P c n - surplusWindow P c n) / gainScale c (movingGain K c) n)
        atTop (𝓝 0) := by
  filter_upwards [eventually_ge_atTop 12,movingGain_pos K] with c hc hg
  have hc' : (4:ℝ) < c := by exact_mod_cast (by omega : 4 < c)
  obtain ⟨hw',he⟩ := movingGain_spec K (by omega : 0 < c)
  obtain ⟨hK,hQ⟩ := le_min_iff.mp hw'
  have ht := Nat.cast_nonneg (α := ℝ) (movingHeight K c)
  have hv := valuationWindow_of_height K hm hi hw hc ht hg hK he.le
  have hf := factorialWindow_of_height hc ht hg hQ he.le
  have hr := (gainScale_ratio_tendsto (by linarith : (1:ℝ) < c) hg.le
    (by linarith : movingGain K c < 2*movingGain K c)).const_mul (2:ℝ)
  rw [mul_zero] at hr
  refine squeeze_zero_norm' ?_ hr
  filter_upwards [hv,hf,eventually_factorial_balance hm hi hn hc'] with n hv' hf' hbal
  have hd : 0 < gainScale c (movingGain K c) n := by
    have hu : 0 < (c:ℝ)-1+movingGain K c := by linarith
    unfold gainScale
    positivity
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hd,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [abs_le] at hv' hf' ⊢
  constructor <;> linarith only [hv'.1,hv'.2,hf'.1,hf'.2,hbal]

theorem exists_moving_compensation :
    ∃ P : ℤ[X], P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank ℚ K ∧
      (∀ k : ℕ, P.eval (k:ℤ) ≠ 0) ∧
      (∀ᶠ c : ℕ in atTop, Tendsto (fun n : ℕ =>
        (missingWindow P c n - surplusWindow P c n) / gainScale c (movingGain K c) n)
          atTop (𝓝 0)) ∧
      (∀ ρ : ℂ, ρ.re = 3/4 → continuedZeta K ρ = 0 →
        ∀ᶠ c : ℕ in atTop, ¬ FactorialGain P c (3/8)) ∧
      ((∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0) ↔
        ∀ g : ℝ, 0 < g → g < 1/2 → ∃ᶠ c : ℕ in atTop, FactorialGain P c g) := by
  obtain ⟨P,hm,hi,hd,hn,hw,he⟩ := exists_factorial_criterion K
  refine ⟨P,hm,hi,hd,hn,factorial_net_moving_height K hm hi hn hw,?_,he⟩
  intro ρ hr hz
  have hne : ρ ≠ 1 := by rintro rfl; norm_num at hr
  exact factorialGain_zero_obstruction K hm hi hn hw (by norm_num : (0:ℝ) < 3/8)
    (by norm_num) (by linarith) hne hz

end FormalDerivativeRiemann.Dedekind
