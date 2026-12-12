import FormalDerivativeRiemann.DedekindMomentDeficit

/-!
# 任意右侧零点都迫使每个充分远的整数中心出现无穷多次单侧缺额
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem momentDeficit_frequently {c R : ℝ} (hc : 1 < c) (hr : 0 < R) (hrc : R ≤ c)
    {ρ : ℂ} (hne : ρ ≠ 1) (hz : continuedZeta K ρ = 0) (hd : ‖(c:ℂ)-ρ‖ < R)
    (B : ℝ) : ∃ᶠ n in atTop, B < momentDeficit K c R n := by
  rw [frequently_atTop]
  intro N
  obtain ⟨D,hD⟩ := ((Set.finite_Iic N).image (momentDeficit K c R)).bddAbove
  obtain ⟨n,hn⟩ := momentDeficit_unbounded K hc hr hrc hne hz hd (max B D)
  refine ⟨n, ?_, (le_max_left _ _).trans_lt hn⟩
  by_contra! h
  exact (not_lt_of_ge (hD (Set.mem_image_of_mem _ h.le))) ((le_max_right _ _).trans_lt hn)

theorem eventually_in_moment_disk {a : ℝ} {ρ : ℂ} (hρ : a < ρ.re) :
    ∀ᶠ c : ℕ in atTop, ‖(c:ℂ)-ρ‖ < (c:ℝ)-a := by
  let D := (ρ.re^2 + ρ.im^2 - a^2) / (2*(ρ.re-a))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop D),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop a)] with c hc ha
  have he := (div_lt_iff₀ (by linarith : 0 < 2*(ρ.re-a))).mp hc
  refine (sq_lt_sq₀ (norm_nonneg _) (sub_nonneg.mpr ha.le)).mp ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, natCast_re, natCast_im]
  nlinarith

theorem momentDeficit_zero_obstruction {a : ℝ} (ha : 0 ≤ a) {ρ : ℂ} (hρ : a < ρ.re)
    (hne : ρ ≠ 1) (hz : continuedZeta K ρ = 0) :
    ∀ᶠ c : ℕ in atTop, ∀ B : ℝ, ∃ᶠ n in atTop, B < momentDeficit K c (c-a) n := by
  filter_upwards [eventually_in_moment_disk hρ, eventually_gt_atTop (1:ℕ)] with c hd hc
  exact momentDeficit_frequently K (by exact_mod_cast hc) ((norm_nonneg _).trans_lt hd)
    (sub_le_self _ ha) hne hz hd

theorem continuedZeta_ne_zero_of_moment_lower {a : ℝ} (ha : 0 ≤ a)
    (h : ∃ᶠ c : ℕ in atTop, ∃ B : ℝ, ∀ᶠ n in atTop, momentDeficit K c (c-a) n ≤ B)
    {ρ : ℂ} (hρ : a < ρ.re) (hne : ρ ≠ 1) : continuedZeta K ρ ≠ 0 := by
  intro hz
  obtain ⟨c,⟨B,hB⟩,hc⟩ := (h.and_eventually
    (momentDeficit_zero_obstruction K ha hρ hne hz)).exists
  obtain ⟨n,hl,hu⟩ := ((hc B).and_eventually hB).exists
  exact (not_lt_of_ge hu) hl

end FormalDerivativeRiemann.Dedekind
