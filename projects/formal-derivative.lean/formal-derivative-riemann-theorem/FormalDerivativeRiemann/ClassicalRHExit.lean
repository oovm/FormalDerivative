import FormalDerivativeRiemann.PrimeErrorObstruction

/-!
# 从真实素幂误差到标准 RiemannHypothesis 的归约
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


theorem reflected_zero {s : ℂ} (hz : riemannZeta s = 0)
    (hn : ¬ ∃ n : ℕ, s = -2 * (n + 1)) (hs : s ≠ 1) :
    riemannZeta (1-s) = 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num [riemannZeta_zero] at hz
  have hg : Gammaℝ s ≠ 0 := by
    rw [ne_eq, Gammaℝ_eq_zero_iff]
    rintro ⟨n, he⟩
    cases n with
    | zero => simp [hs0] at he
    | succ n => exact hn ⟨n, by rw [he, Nat.cast_succ, neg_mul]⟩
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff, or_iff_left hg] at hz
  rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hs.symm), completedRiemannZeta_one_sub,
    hz, zero_div]

theorem rh_of_psi_error
    (h : ∀ a : ℝ, 1 / 2 < a → a < 1 → (fun n : ℕ => Chebyshev.psi n - (n : ℝ)) =O[atTop] fun n => (n : ℝ)^a) :
    RiemannHypothesis := by
  have hu (s : ℂ) (hz : riemannZeta s = 0) : s.re ≤ 1/2 := by
    by_contra! hs
    have ht : s.re < 1 := lt_of_not_ge (fun h1 => riemannZeta_ne_zero_of_one_le_re h1 hz)
    obtain ⟨a, ha, has⟩ := exists_between hs
    exact psi_error_not_isBigO_of_zero hz (by linarith : 0 ≤ a) has (h a ha (has.trans ht))
  intro s hz hn hs
  have hl := hu _ (reflected_zero hz hn hs)
  rw [sub_re, one_re] at hl
  exact le_antisymm (hu _ hz) (by linarith)

end FormalDerivativeRiemann.ClassicalZeta
