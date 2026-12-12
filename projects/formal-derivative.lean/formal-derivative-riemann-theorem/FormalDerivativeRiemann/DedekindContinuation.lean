import FormalDerivativeRiemann.DedekindScaleCover

/-!
# 从理想乘法和光滑格点差分恢复正实部半平面上的 Dedekind ζ

选取权重和尺度只用于定义；任意分母非零的尺度都计算同一值。点 1 的取值不参与定理。
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def continuedZeta (s : ℂ) : ℂ :=
  if hs : s ≠ 1 then
    let m := (exists_zetaScale_nonzero K hs).choose
    smoothReadout (Classical.choice (logWeight_nonempty K)) m (Module.finrank ℚ K) s /
      zetaScale K m s
  else 0

theorem continuedZeta_eq_readout (W : LogWeight K) {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1)
    {m : ℕ} (hm : 1 < m) (hn : zetaScale K m s ≠ 0) :
    continuedZeta K s = smoothReadout W m (Module.finrank ℚ K) s / zetaScale K m s := by
  let n := (exists_zetaScale_nonzero K hne).choose
  have h : 1 < n ∧ zetaScale K n s ≠ 0 := (exists_zetaScale_nonzero K hne).choose_spec
  let _ : NeZero n := ⟨(zero_lt_one.trans h.1).ne'⟩
  let _ : NeZero m := ⟨(zero_lt_one.trans hm).ne'⟩
  rw [continuedZeta, dite_eq_left hne]
  exact smoothReadout_quotient_eq (Classical.choice (logWeight_nonempty K)) W n m hs h.2 hn

theorem continuedZeta_eq_series {s : ℂ} (hs : 1 < s.re) :
    continuedZeta K s = dedekindZeta K s := by
  let W := Classical.choice (logWeight_nonempty K)
  have hn := zetaScale_nonzero K (m := 2) (by decide) hs.ne'
  have he : s ≠ 1 := fun h => hs.ne' (by rw [h, one_re])
  rw [continuedZeta_eq_readout K W (zero_lt_one.trans hs) he (by decide : 1 < 2) hn,
    smoothReadout_eq W 2 _ hs]
  exact mul_div_cancel_left₀ _ hn

theorem continuedZeta_differentiable {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    DifferentiableAt ℂ (continuedZeta K) s := by
  obtain ⟨m,hm,hn⟩ := exists_zetaScale_nonzero K hne
  let _ : NeZero m := ⟨(zero_lt_one.trans hm).ne'⟩
  let W := Classical.choice (logWeight_nonempty K)
  have hd := (smoothReadout_differentiable W m hs).div (zetaScale_differentiable K m s) hn
  apply hd.congr_of_eventuallyEq
  have hu : ∀ᶠ z : ℂ in 𝓝 s, 0 < z.re := continuous_re.continuousAt.eventually (lt_mem_nhds hs)
  filter_upwards [hu, eventually_ne_nhds hne,
    (zetaScale_differentiable K m s).continuousAt.eventually (eventually_ne_nhds hn)] with z hz he ha
  exact continuedZeta_eq_readout K W hz he hm ha

theorem continuedZeta_analytic :
    AnalyticOnNhd ℂ (continuedZeta K) {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  have ho : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
    by
      have h₁ : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
      have h₂ : IsOpen {s : ℂ | s ≠ 1} := isClosed_singleton.isOpen_compl
      exact h₁.inter h₂
  apply DifferentiableOn.analyticOnNhd _ ho
  exact fun s hs => (continuedZeta_differentiable K hs.1 hs.2).differentiableWithinAt

theorem continuedZeta_ne_zero_of_one_le {s : ℂ} (hs : 1 ≤ s.re) (hne : s ≠ 1) :
    continuedZeta K s ≠ 0 := by
  rcases hs.eq_or_lt with he | h
  · exact continuation_ne_zero_on_one K he.symm hne
      (continuedZeta_differentiable K (zero_lt_one.trans_le hs) hne)
      (fun _ h' => continuedZeta_eq_series K h')
  rw [continuedZeta_eq_series K h]
  exact dedekindZeta_ne_zero K h

theorem continuedZeta_zero_iff_readout (W : LogWeight K) {m : ℕ} (hm : 1 < m)
    {s : ℂ} (hs : 0 < s.re) (hlt : s.re < 1) :
    continuedZeta K s = 0 ↔ smoothReadout W m (Module.finrank ℚ K) s = 0 := by
  have hn := zetaScale_nonzero K hm hlt.ne
  have he : s ≠ 1 := fun h => hlt.ne (by rw [h, one_re])
  rw [continuedZeta_eq_readout K W hs he hm hn, div_eq_zero_iff, or_iff_left hn]

end FormalDerivativeRiemann.Dedekind
