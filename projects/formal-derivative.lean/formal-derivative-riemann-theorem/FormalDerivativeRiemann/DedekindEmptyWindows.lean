import FormalDerivativeRiemann.DedekindQuadraticWitness

/-!
# 任意预先指定的有限批窗口可在同一个二次数域全部失效
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem primeWindow_zero_of_no_reductions (K : Type*) [Field K] [NumberField K]
    (c : ℝ) (n : ℕ)
    (h : ∀ p ∈ momentWindow c n, p.Prime → IsEmpty (𝓞 K →+* ZMod p)) :
    primeWindowMoment K c n = 0 := by
  apply sum_eq_zero
  intro p hp
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  let _ : IsEmpty (𝓞 K →+* ZMod p) := h p hm he
  rw [momentTerm,ite_eq_right he.ne_zero,normMangoldt_at_prime K he,
    linearMultiplicity_eq_reductions K he]
  simp

theorem exists_quadratic_empty_windows (W : Finset (ℝ × ℕ)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ ∀ w ∈ W, primeWindowMoment K w.1 w.2 = 0 := by
  classical
  let S := W.biUnion fun w => (momentWindow w.1 w.2).filter Nat.Prime
  have hs : ∀ p ∈ S, p.Prime := by
    intro p hp
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hw).2
  obtain ⟨K,hK,hN,h₂,h⟩ := exists_quadratic_no_reductions S hs
  refine ⟨K,hK,hN,h₂,fun w hw => primeWindow_zero_of_no_reductions K _ _ ?_⟩
  intro p hp he
  exact h p (mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨hp,he⟩⟩)

theorem gain_target_pos {c g : ℝ} (hc : 1 < c) (hg : 0 < g) (n : ℕ) :
    0 < (n.factorial:ℝ)/(c-1)^(n+1) - n.factorial/(c-1+g)^(n+1) := by
  have ht := sub_pos.mpr hc
  apply sub_pos.mpr
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (pow_lt_pow_left₀ (by linarith) ht.le n.succ_ne_zero)

theorem exists_quadratic_failing_windows (W : Finset (ℝ × ℕ)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ ∀ w ∈ W, 1 < w.1 → ∀ g : ℝ, 0 < g →
        primeWindowMoment K w.1 w.2 <
          (w.2.factorial:ℝ)/(w.1-1)^(w.2+1) - w.2.factorial/(w.1-1+g)^(w.2+1) := by
  obtain ⟨K,hK,hN,h₂,h⟩ := exists_quadratic_empty_windows W
  refine ⟨K,hK,hN,h₂,fun w hw hc g hg => ?_⟩
  rw [h w hw]
  exact gain_target_pos hc hg _

end FormalDerivativeRiemann.Dedekind
