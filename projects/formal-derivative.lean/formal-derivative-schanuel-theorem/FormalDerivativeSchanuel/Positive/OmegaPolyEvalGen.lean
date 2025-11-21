import FormalDerivativeSchanuel.Positive.OmegaPolyBoundGen

/-!
# 一般有限域上截断多项式的系数稳定性与求值传递（25 号 · 「验收按所有 q」）

* **系数稳定**：`j ≤ N` 时 `coeff_j P(t,S_N) = coeff_j P(t,Ω)`，故 `P(t,Ω)=0` 时
  `coeff_j P(t,S_N) → 0`；
* **二重求值展开**：`(P.eval q)(c) = Σ_k (P.coeff k)(c)·(q(c))^k`；
* **求值连续性**：`q_N(c) → 0` ⇒ `(P.eval q_N)(c) → (P.coeff 0)(c)`。

这是 q=2 版 `Positive.OmegaTruncPoly/OmegaPolyEval` 的一般化。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter Polynomial
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-! ## 系数稳定性 -/

/-- **截断幂的系数一致**：`a ≤ N` 时 `coeff_a (S_N^k) = coeff_a (Ω^k)`。 -/
theorem coeff_omegaTruncG_pow_eq {N k a : ℕ} (ha : a ≤ N) :
    PowerSeries.coeff a (omegaTruncG F N ^ k)
      = PowerSeries.coeff a (omegaSeriesG F ^ k) := by
  induction k generalizing a with
  | zero => rw [pow_zero, pow_zero]
  | succ k ih =>
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hxsum : x.1 + x.2 = a := (Finset.HasAntidiagonal.mem_antidiagonal).mp hx
      have hx1 : x.1 ≤ N := by omega
      have hx2 : x.2 ≤ N := by omega
      rw [ih hx1, coeff_omegaTruncG F hx2, coeff_omegaSeriesG]

/-- **单项系数稳定**：`j ≤ N` 时 `C(t)·S_N^k` 与 `C(t)·Ω^k` 的第 `j` 个系数相同。 -/
theorem coeff_coe_mul_pow_trunc_eq (C : Polynomial (LaurentSeries F)) (N k j : ℕ) (hN : j ≤ N) :
    PowerSeries.coeff j ((C : PowerSeries (LaurentSeries F)) * omegaTruncG F N ^ k)
      = PowerSeries.coeff j ((C : PowerSeries (LaurentSeries F)) * omegaSeriesG F ^ k) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [coeff_omegaTruncG_pow_eq F (N := N) (k := k) (a := x.2) (by omega)]

/-- **系数稳定**：`j ≤ N` 时 `coeff_j P(t,S_N) = coeff_j P(t,Ω)`。 -/
theorem coeff_polySubstG_trunc_eq (P : Polynomial (Polynomial (LaurentSeries F)))
    {N j : ℕ} (hN : j ≤ N) :
    PowerSeries.coeff j (polySubstG F P (omegaTruncG F N))
      = PowerSeries.coeff j (polySubstG F P (omegaSeriesG F)) := by
  rw [polySubstG, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [polySubstG, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using
    coeff_coe_mul_pow_trunc_eq F (P.coeff k) N k j hN

/-- **截断系数趋于零**：若 `P(t,Ω)=0`，则每个 `coeff_j P(t,S_N)` 最终为零。 -/
theorem tendsto_coeff_polySubstG_trunc (P : Polynomial (Polynomial (LaurentSeries F)))
    (hP : polySubstG F P (omegaSeriesG F) = 0) (j : ℕ) :
    Tendsto (fun N => PowerSeries.coeff j (polySubstG F P (omegaTruncG F N)))
      atTop (𝓝 0) := by
  have hev : (fun N => PowerSeries.coeff j (polySubstG F P (omegaTruncG F N)))
      =ᶠ[atTop] fun _ => (0 : LaurentSeries F) := by
    filter_upwards [Filter.eventually_atTop.mpr ⟨j, fun N hN => hN⟩] with N hN
    rw [coeff_polySubstG_trunc_eq F (P := P) hN, hP, map_zero]
  exact tendsto_const_nhds.congr' hev.symm

/-! ## 求值传递 -/

/-- **二重求值展开**：`(P.eval q)(c) = Σ_k (P.coeff k)(c)·(q(c))^k`。 -/
theorem eval_eval_eq_sum_q (P : Polynomial (Polynomial (LaurentSeries F)))
    (q : Polynomial (LaurentSeries F)) (c : LaurentSeries F) :
    (P.eval q).eval c
      = ∑ k ∈ P.support, (P.coeff k).eval c * (q.eval c) ^ k := by
  have h1 : P.eval q = ∑ k ∈ P.support, P.coeff k * q ^ k := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [h1, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.eval_mul, Polynomial.eval_pow]

/-- 有限和极限（逐项收敛）。 -/
theorem tendsto_sum_finsetG {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → LaurentSeries F} {a : ι → LaurentSeries F}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun N => ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
      have h1 : Tendsto (f i) atTop (𝓝 (a i)) := h i (Finset.mem_insert_self i s)
      have h2 : Tendsto (fun N => ∑ j ∈ s, f j N) atTop (𝓝 (∑ j ∈ s, a j)) :=
        ih fun j hj => h j (Finset.mem_insert_of_mem hj)
      have hsum := h1.add h2
      simpa only [Finset.sum_insert hi] using hsum

/-- **求值连续性**：`q_N(c) → 0` ⇒ `(P.eval q_N)(c) → (P.coeff 0)(c)`。 -/
theorem tendsto_eval_eval_zero_q (P : Polynomial (Polynomial (LaurentSeries F)))
    (q : ℕ → Polynomial (LaurentSeries F)) (c : LaurentSeries F)
    (hq : Tendsto (fun N => (q N).eval c) atTop (𝓝 0)) :
    Tendsto (fun N => (P.eval (q N)).eval c) atTop (𝓝 ((P.coeff 0).eval c)) := by
  have hterm : ∀ k ∈ P.support,
      Tendsto (fun N => (P.coeff k).eval c * ((q N).eval c) ^ k) atTop
        (𝓝 (if k = 0 then (P.coeff 0).eval c else 0)) := by
    intro k _
    by_cases hk0 : k = 0
    · subst hk0
      simpa using tendsto_const_nhds
    · have hpow : Tendsto (fun N => ((q N).eval c) ^ k) atTop (𝓝 (0 : LaurentSeries F)) := by
        simpa [zero_pow hk0] using hq.pow k
      have h := hpow.const_mul ((P.coeff k).eval c)
      simpa [hk0] using h
  have hsum : Tendsto (fun N => ∑ k ∈ P.support,
      (P.coeff k).eval c * ((q N).eval c) ^ k) atTop
      (𝓝 (∑ k ∈ P.support, if k = 0 then (P.coeff 0).eval c else 0)) :=
    tendsto_sum_finsetG F P.support hterm
  have hsumval : (∑ k ∈ P.support, if k = 0 then (P.coeff 0).eval c else 0)
      = (P.coeff 0).eval c := by
    by_cases h : 0 ∈ P.support
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        simp [hk0]
      · intro h0
        exact absurd h h0
    · have hc0 : P.coeff 0 = 0 := by
        by_contra hc
        exact h ((Polynomial.mem_support_iff).mpr hc)
      have hzero : (∑ k ∈ P.support, if k = 0 then (P.coeff 0).eval c else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        by_cases hk0 : k = 0
        · subst hk0
          exact absurd hk h
        · simp [hk0]
      rw [hzero, hc0]
      simp
  rw [← hsumval]
  exact hsum.congr fun N => (eval_eval_eq_sum_q F P (q N) c).symm

end OmegaGen
end Positive
end FormalDerivativeSchanuel
