import FormalDerivativeRiemann.DedekindMomentDisk

/-!
# 由实际素理想幂的对数矩计算修正读数的每一阶导数
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def logMoment (c : ℝ) (n : ℕ) : ℂ :=
  LSeries (LSeries.logMul^[n] (normMangoldt K)) c

theorem mangoldt_abscissa_lt {c : ℝ} (hc : 1 < c) :
    LSeries.abscissaOfAbsConv (normMangoldt K) < (c : ℂ).re := by
  obtain ⟨b,hb,hbc⟩ := exists_between hc
  have hs : LSeriesSummable (normMangoldt K) b :=
    (continued_logDeriv_series K (s := b) hb).summable
  exact hs.abscissaOfAbsConv_le.trans_lt (by simpa using hbc)

theorem iteratedDeriv_shift_inv (u : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => (u-z)⁻¹) 0 = n.factorial / u^(n+1) := by
  rw [iteratedDeriv_comp_const_sub n (Inv.inv : ℂ → ℂ) u]
  simp only [sub_zero, smul_eq_mul]
  rw [iteratedDeriv_eq_iterate, iter_deriv_inv, show (-1:ℤ) - ↑n = -↑(n+1:ℕ) by omega,
    zpow_neg, zpow_natCast, ← mul_assoc, ← mul_assoc, ← mul_pow]
  simp [div_eq_mul_inv]

theorem bufferedReading_jet {c R : ℝ} (hc : 1 < c) (hr : 0 < R) (m n : ℕ) :
    iteratedDeriv n (bufferedReading K c R m) 0 =
      logMoment K c n - n.factorial / ((c:ℂ)-1)^(n+1) + m * (n.factorial / (R:ℂ)^(n+1)) := by
  let g (z : ℂ) := LSeries (normMangoldt K) (c-z)
  let a (z : ℂ) := ((c:ℂ)-1-z)⁻¹
  let b (z : ℂ) := (m:ℂ)*((R:ℂ)-z)⁻¹
  have he : bufferedReading K c R m =ᶠ[𝓝 0] g - a + b := by
    have ht : ∀ᶠ z : ℂ in 𝓝 0, 1 < ((c:ℂ)-z).re :=
      (show ContinuousAt (fun z : ℂ => ((c:ℂ)-z).re) 0 by fun_prop).eventually
        (lt_mem_nhds (by simpa using hc))
    filter_upwards [ht] with z hz
    simp only [bufferedReading, primeBoundary_series K hz, Pi.add_apply, Pi.sub_apply, g, a, b,
      one_div, sub_right_comm (c:ℂ) z 1]
  have hd := mangoldt_abscissa_lt K hc
  have hg : AnalyticAt ℂ g 0 :=
    (LSeries_analyticOnNhd (normMangoldt K) ((c:ℂ)-0) (by rw [sub_zero]; exact hd)).comp
      (show AnalyticAt ℂ (fun w : ℂ => (c:ℂ)-w) 0 by fun_prop)
  have ha : AnalyticAt ℂ a 0 := by
    have hn : (c:ℂ) ≠ 1 := by exact_mod_cast hc.ne'
    exact (show AnalyticAt ℂ (fun w : ℂ => (c:ℂ)-1-w) 0 by fun_prop).inv
      (by simp [sub_ne_zero.mpr hn])
  have hb : AnalyticAt ℂ b 0 := by
    exact analyticAt_const.mul ((show AnalyticAt ℂ (fun w : ℂ => (R:ℂ)-w) 0 by fun_prop).inv
      (by simp [hr.ne']))
  rw [he.iteratedDeriv_eq n, iteratedDeriv_add (hg.sub ha).contDiffAt hb.contDiffAt,
    iteratedDeriv_sub hg.contDiffAt ha.contDiffAt]
  unfold a b g logMoment
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_shift_inv, iteratedDeriv_shift_inv,
    iteratedDeriv_comp_const_sub]
  simp only [sub_zero, smul_eq_mul]
  rw [ LSeries_iteratedDeriv n hd,
    ← mul_assoc, ← mul_pow]
  simp

end FormalDerivativeRiemann.Dedekind
