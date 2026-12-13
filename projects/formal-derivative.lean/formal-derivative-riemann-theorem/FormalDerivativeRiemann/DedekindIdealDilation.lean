import FormalDerivativeRiemann.DedekindMellinReflection
import FormalDerivativeRiemann.DedekindIdealSeries

/-!
# 理想范数伸缩与单个无穷位核

保留每层理想数。把绝对积分逐层化为同一核的绝对积分乘以
理想级数项的范数，再交换求和与积分。
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def idealDilation (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, normCount K n * f (n * t)

theorem idealDilation_norm_integral (f : ℝ → ℂ) (s : ℂ) (n : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * (normCount K n * f (n * t))‖) =
    ‖LSeries.term (normCount K) s n‖ *
      ∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * f t‖ := by
  by_cases hn : n = 0
  · simp [hn]
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let b := fun t : ℝ => (t : ℂ) ^ (s - 1) * f t
  have eq : Set.EqOn
      (fun t : ℝ => ‖(t : ℂ) ^ (s - 1) * (normCount K n * f (n * t))‖)
      (fun t : ℝ => ‖LSeries.term (normCount K) s n‖ * (n * ‖b (n * t)‖)) (Set.Ioi 0) := by
    intro t ht
    dsimp only [b]
    have hnrm (z : ℂ) : (n : ℝ) * ‖z‖ = ‖(n : ℂ) * z‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [hnrm, ← norm_mul, LSeries.term_of_ne_zero hn, ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hp.le (le_of_lt ht), ofReal_natCast,
      cpow_sub _ _ hne, cpow_one]
    congr 1
    have hpow : (n : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (.inl hne)
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi eq, integral_const_mul,
    integral_const_mul, integral_comp_mul_left_Ioi (fun t => ‖b t‖) 0 hp, mul_zero,
    smul_eq_mul, mul_inv_cancel_left₀ hp.ne']

theorem idealDilation_mellin {f : ℝ → ℂ} {s : ℂ} (hs : 1 < s.re)
    (hf : MellinConvergent f s) :
    mellin (idealDilation K f) s = dedekindZeta K s * mellin f s := by
  let g := fun (n : ℕ) (t : ℝ) => (t : ℂ) ^ (s - 1) * (normCount K n * f (n * t))
  have hi (n : ℕ) : IntegrableOn (g n) (Set.Ioi 0) := by
    by_cases hn : n = 0
    · simp [g, hn]
    have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact ((MellinConvergent.comp_mul_left hp).mpr hf).const_smul (normCount K n)
  have hsum : Summable fun n => ∫ t in Set.Ioi (0 : ℝ), ‖g n t‖ := by
    have h : Summable (LSeries.term (normCount K) s) := (normCount_summable_iff K).mpr hs
    exact (h.norm.mul_right _).congr fun n => (idealDilation_norm_integral K f s n).symm
  have he (n : ℕ) : (∫ t in Set.Ioi (0 : ℝ), g n t) =
      LSeries.term (normCount K) s n * mellin f s := by
    by_cases hn : n = 0
    · simp [g, hn]
    have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    change mellin (fun t : ℝ => normCount K n • f (n * t)) s = _
    rw [mellin_const_smul (fun t : ℝ => f (n * t)), mellin_comp_mul_left f s hp,
      LSeries.term_of_ne_zero hn, ofReal_natCast, cpow_neg, smul_eq_mul, smul_eq_mul,
      div_eq_mul_inv, mul_assoc]
  have ht : mellin (idealDilation K f) s =
      ∫ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, g n t := by
    simp only [mellin, idealDilation, smul_eq_mul, g, tsum_mul_left]
  rw [ht, ← integral_tsum_of_summable_integral_norm hi hsum, ← normCount_LSeries, LSeries,
    ← tsum_mul_right]
  exact tsum_congr he

/-- The local profile need only account for the archimedean factors and the discriminant.
The ideal series and the Jacobian of the power substitution are recovered here. -/
theorem matches_of_idealDilation (P : WeakFEPair ℂ) (f : ℝ → ℂ)
    (hexp : ∀ t : ℝ, 0 < t → P.f t - P.f₀ = idealDilation K f (t ^ P.k))
    (hf : ∃ᶠ x : ℝ in 𝓝[>] 2, HasMellin f (x : ℂ) (completionFactor K x)) :
    matchesIdealSeries K P (P.k : ℂ)⁻¹ := by
  apply (hf.and_eventually (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] 2, x ∈ Set.Ioi 2)).mono
  rintro x ⟨hx,h2⟩
  have hs : 1 < (x : ℂ).re := lt_trans (by norm_num : (1 : ℝ) < 2) h2
  have he : mellin (fun t => P.f t - P.f₀) (P.k * (x : ℂ)) =
      mellin (fun t => idealDilation K f (t ^ P.k)) (P.k * (x : ℂ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [hexp t ht]
  rw [he, mellin_comp_rpow, abs_of_pos P.hk, mul_div_cancel_left₀ _
    (ofReal_ne_zero.mpr P.hk.ne'), idealDilation_mellin K hs hx.1, hx.2,
    ← Complex.coe_smul, ofReal_inv, smul_eq_mul, mul_comm (dedekindZeta K x)]

end FormalDerivativeRiemann.Dedekind
