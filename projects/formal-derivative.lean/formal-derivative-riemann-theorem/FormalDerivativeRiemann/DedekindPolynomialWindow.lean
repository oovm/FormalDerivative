import FormalDerivativeRiemann.DedekindPrimitivePolynomial

/-!
# 同一个整系数多项式在移动窗口上精确恢复一次分解重数
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def residueRootCount (P : ℤ[X]) (p : ℕ) : ℕ :=
  Nat.card {x : ZMod p // (P.map (Int.castRingHom (ZMod p))).eval x = 0}

noncomputable def polynomialWindow (P : ℤ[X]) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ momentWindow c n with p.Prime,
    (residueRootCount P p : ℝ) * (Real.log p)^(n+1) / (p:ℝ)^c

variable {K : Type*} [Field K] [NumberField K]

theorem linearMultiplicity_eq_root_count (θ : 𝓞 K) {p : ℕ} (hp : p.Prime)
    (he : ¬ p ∣ θ.exponent) : linearMultiplicity K p = residueRootCount (minpoly ℤ θ) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact (linearMultiplicity_eq_reductions K hp).trans (Nat.card_congr (reductionRootEquiv θ he))

theorem window_above_threshold {c : ℝ} (hc : 4 < c) {n D : ℕ}
    (hn : (c+2)*Real.log D < n*Real.log 2) {p : ℕ} (hp : p ∈ momentWindow c n) : D < p := by
  obtain ⟨h₁,h₂,_⟩ := (mem_momentWindow hc n p).mp hp
  by_contra! h
  have hl := Real.log_le_log (by exact_mod_cast h₁ : (0:ℝ) < p)
    (by exact_mod_cast h : (p:ℝ) ≤ D)
  exact hn.not_ge (h₂.trans (mul_le_mul_of_nonneg_left hl (by linarith)))

theorem primeWindow_eq_polynomial (θ : 𝓞 K) (he : 0 < θ.exponent)
    {c : ℝ} (hc : 4 < c) {n : ℕ} (hn : (c+2)*Real.log θ.exponent < n*Real.log 2) :
    primeWindowMoment K c n = polynomialWindow (minpoly ℤ θ) c n := by
  apply sum_congr rfl
  intro p hp
  obtain ⟨hm,hp⟩ := mem_filter.mp hp
  have hnd : ¬ p ∣ θ.exponent := fun h =>
    (window_above_threshold hc hn hm).not_ge (Nat.le_of_dvd he h)
  rw [momentTerm,ite_eq_right hp.ne_zero,normMangoldt_at_prime K hp,
    linearMultiplicity_eq_root_count θ hp hnd, pow_succ]
  ring

theorem eventually_primeWindow_eq_polynomial (θ : 𝓞 K) (he : 0 < θ.exponent)
    {c : ℝ} (hc : 4 < c) :
    ∀ᶠ n in atTop, primeWindowMoment K c n = polynomialWindow (minpoly ℤ θ) c n := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((c+2)*Real.log θ.exponent/Real.log 2))] with n hn
  exact primeWindow_eq_polynomial θ he hc ((div_lt_iff₀ hl).mp hn)

end FormalDerivativeRiemann.Dedekind
