import FormalDerivativeRiemann.DedekindTableGain

/-!
# 固定增益与随中心衰减的增益：真正区分离线零点的量词
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

variable {K} {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K))

theorem tableGain_zero_obstruction {g : ℝ} (hg : g ≤ 1)
    {ρ : ℂ} (hr : 1-g < ρ.re) (hne : ρ ≠ 1) (hz : continuedZeta K ρ = 0) :
    ∀ᶠ c : ℕ in atTop, ¬ TableGain b c g := by
  have ho := windowDeficit_zero_obstruction K (sub_nonneg.mpr hg) hr hne hz
  filter_upwards [ho,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (1-g))] with c hc hcg
  intro ht
  obtain ⟨n,hl,hu⟩ := ((hc 1).and_eventually ht).exists
  have hp := sub_pos.mpr hcg
  rw [windowDeficit, lt_div_iff₀ (by positivity), one_mul] at hl
  rw [← primeWindowMoment_eq_table b,
    show (c:ℝ)-1+g = c-(1-g) by ring] at hu
  linarith only [hl,hu,primeWindowMoment_le K c n]

theorem right_half_iff_fixed_table_gains :
    (∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0) ↔
    ∀ g : ℝ, 0 < g → g < 1/2 → ∃ᶠ c : ℕ in atTop, TableGain b c g := by
  constructor
  · intro h g _ hg
    have hu := (right_half_iff_table_moment b).mp h (1-g) (by linarith)
    refine hu.mono fun c hc => ?_
    rwa [show (c:ℝ)-(1-g) = c-1+g by ring] at hc
  · intro h ρ hr hn hz
    obtain ⟨g,hg,hg'⟩ := exists_between
      (show max 0 (1-ρ.re) < 1/2 by rw [max_lt_iff]; constructor <;> linarith)
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hg
    exact (h g h₁ hg') (tableGain_zero_obstruction b (by linarith : g ≤ 1)
      (by linarith : 1-g < ρ.re) hn hz)

theorem tableGain_three_quarters {ρ : ℂ} (hr : ρ.re = 3/4)
    (hz : continuedZeta K ρ = 0) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ c : ℕ in atTop, TableGain b c (A/c) ∧ ¬ TableGain b c (3/8) := by
  have hn : ρ ≠ 1 := by rintro rfl; norm_num at hr
  exact ((tendsto_natCast_atTop_atTop.eventually (tableGain_inverse_center b hA))).and
    (tableGain_zero_obstruction b (by norm_num : (3:ℝ)/8 ≤ 1) (by linarith) hn hz)

end FormalDerivativeRiemann.Dedekind
