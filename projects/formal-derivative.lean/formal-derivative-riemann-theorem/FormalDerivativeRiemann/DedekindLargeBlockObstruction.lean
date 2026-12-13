import FormalDerivativeRiemann.DedekindValueShiftObstruction

/-!
# 假想的离线零点与任意大的连续取值可同时存在
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

/-- 先固定同一数域的生成多项式，再量化零点、中心、缺额倍数和取值门槛。 -/
theorem exists_polynomial_large_block_obstruction :
    ∃ P : ℤ[X], P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank ℚ K ∧
    ∀ (ρ : ℂ) (g : ℝ), g ≤ 1 → 1-g < ρ.re → ρ ≠ 1 → continuedZeta K ρ = 0 →
      ∀ᶠ c : ℕ in atTop, ∀ M : ℝ, ∃ᶠ n : ℕ in atTop,
        valueWindow P c n <
          (n.factorial:ℝ)/((c:ℝ)-1)^(n+1) - M * (n.factorial/((c:ℝ)-1+g)^(n+1)) ∧
        ∀ B : ℝ, ∃ᶠ b : ℕ in atTop,
          blockHit P (momentWindow c n) (sampleWeight c n) (sampleLength c n) b =
            valueWindow P c n ∧
          ∀ k ∈ range (sampleLength c n), P.eval ((b+k:ℕ):ℤ) ≠ 0 ∧
            B < Real.log (P.eval ((b+k:ℕ):ℤ)).natAbs ∧
            (P.eval (k:ℤ) ≠ 0 → B < outsideHit (momentWindow c n) (fun p => Real.log p)
              (P.eval ((b+k:ℕ):ℤ))) := by
  obtain ⟨P,hm,hi,hd,hw,_⟩ := exists_integer_value_criterion K
  have hdeg : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp
    (hd.symm ▸ Module.finrank_pos : 0 < P.natDegree)
  refine ⟨P,hm,hi,hd,?_⟩
  intro ρ g hg hr hn hz
  filter_upwards [windowDeficit_zero_obstruction K (sub_nonneg.mpr hg) hr hn hz,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (max 4 (1-g)))]
    with c hc hc'
  obtain ⟨h₄,hg'⟩ := max_lt_iff.mp hc'
  intro M
  refine ((hc M).and_eventually (hw c h₄)).mono ?_
  intro n h
  obtain ⟨h₁,h₂⟩ := h
  constructor
  · have hp := sub_pos.mpr hg'
    rw [windowDeficit,lt_div_iff₀ (by positivity)] at h₁
    rw [show (c:ℝ)-1+g = c-(1-g) by ring]
    have hl := (valueWindow_le P c n).trans (h₂.symm.le.trans (primeWindowMoment_le K c n))
    linarith only [h₁,hl]
  · intro B
    refine (exists_large_matching_block hdeg (momentWindow c n) (sampleLength c n) B).mono ?_
    intro b hb
    exact ⟨(hb.1 _).trans (valueWindow_eq_blockHit P c n).symm,hb.2⟩

end FormalDerivativeRiemann.Dedekind
