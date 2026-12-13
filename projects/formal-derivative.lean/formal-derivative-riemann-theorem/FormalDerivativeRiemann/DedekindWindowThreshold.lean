import FormalDerivativeRiemann.DedekindEmptyWindows

/-!
# 每个固定数域的窗口最终为正，但二次数域之间不存在共同起点
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem primeWindow_eventually_pos (K : Type*) [Field K] [NumberField K]
    {c : ℝ} (hc : 4 < c) : ∀ᶠ n : ℕ in atTop, 0 < primeWindowMoment K c n := by
  obtain ⟨κ,hκ,_,h⟩ := tableMoment_tangent_lower K
  have hp : 0 < c := by linarith
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  filter_upwards [h c hc] with n hn
  rw [primeWindowMoment_eq_table b]
  exact (gain_target_pos (by linarith : 1 < c) (div_pos hκ hp) n).trans_le (hn b)

theorem quadratic_empty_prefix_then_pos {c : ℝ} (hc : 4 < c) (N : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 2 ∧
      (∀ n ≤ N, primeWindowMoment K c n = 0) ∧
      ∀ᶠ n : ℕ in atTop, 0 < primeWindowMoment K c n := by
  classical
  let W := (range (N+1)).image (fun n => (c,n))
  obtain ⟨K,hK,hN,h₂,h⟩ := exists_quadratic_empty_windows W
  refine ⟨K,hK,hN,h₂,fun n hn => ?_,primeWindow_eventually_pos K hc⟩
  exact h (c,n) (mem_image.mpr ⟨n,mem_range.mpr (by omega),rfl⟩)

theorem no_uniform_quadratic_window_threshold {c : ℝ} (hc : 4 < c) :
    ¬ ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      ∀ n ≥ N, 0 < primeWindowMoment K c n := by
  rintro ⟨N,h⟩
  obtain ⟨K,hK,hN,h₂,he,_⟩ := quadratic_empty_prefix_then_pos hc N
  exact (h K h₂ N le_rfl).ne' (he N le_rfl)

end FormalDerivativeRiemann.Dedekind
