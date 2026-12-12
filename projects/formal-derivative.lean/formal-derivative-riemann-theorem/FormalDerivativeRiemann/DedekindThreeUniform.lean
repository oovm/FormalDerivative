import FormalDerivativeRiemann.DedekindZeroFreeBand

/-!
# 从形式对数导数的三点正性和理想级数首项得到统一乘积下界
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem dedekindZeta_horizontal_limit (z : ℂ) (hz : z.re = 0) :
    Tendsto (fun x : ℝ => dedekindZeta K (x+z)) atTop (𝓝 1) := by
  let f (n : ℕ) := normCount K n / (n : ℂ)^z
  have hterm (s : ℂ) (n : ℕ) :
      LSeries.term f s n = LSeries.term (normCount K) (s+z) n := by
    by_cases hn : n = 0
    · simp [hn]
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, cpow_add _ _
      (Nat.cast_ne_zero.mpr hn), mul_comm, ← div_div]
  have hf : LSeriesSummable f 2 :=
    ((normCount_summable_iff K (s := 2+z)).mpr (by simp [hz])).congr
      fun n => (hterm 2 n).symm
  have h := LSeries.tendsto_atTop (f := f)
    (hf.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
  rw [show f 1 = 1 by simp [f,normCount_one]] at h
  refine h.congr fun x => ?_
  rw [← normCount_LSeries, LSeries, LSeries]
  exact tsum_congr (hterm x)

theorem threeProd_horizontal_limit {z : ℂ} (hz : z.re = 0) :
    Tendsto (threeProd K z) atTop (𝓝 1) := by
  have h₀ := dedekindZeta_horizontal_limit K 0 rfl
  simp only [add_zero] at h₀
  unfold threeProd
  simpa only [norm_one, one_pow, one_mul] using
    ((h₀.norm.pow 3).mul ((dedekindZeta_horizontal_limit K z hz).norm.pow 4)).mul
      (dedekindZeta_horizontal_limit K (z+z) (by simp [hz])).norm

theorem one_le_threeProd {z : ℂ} (hz : z.re = 0) {σ : ℝ} (hs : 1 < σ) :
    1 ≤ threeProd K z σ := by
  refine le_of_tendsto (threeProd_horizontal_limit K hz) ?_
  filter_upwards [eventually_ge_atTop σ] with x hx
  rw [← exp_threeLog K hz (hs.trans_le hx), ← exp_threeLog K hz hs]
  exact Real.exp_le_exp.mpr (threeLog_antitone K hz hs (hs.trans_le hx) hx)

end FormalDerivativeRiemann.Dedekind
