import FormalDerivativeSchanuel.Positive.OmegaTruncPoly
import FormalDerivativeSchanuel.Positive.OmegaZeroK

/-!
# 截断多项式的系数稳定性与求值传递（25 号 · 第 2 步·超越层，q = 2）

把 `P(t,Ω)=0` 的信息沿截断 `S_N → Ω` 与求值 `t ↦ c = θ^{2^i}` 传递：

* **系数稳定**：固定 `j`，当 `N ≥ j` 时 `coeff_j P(t,S_N) = coeff_j P(t,Ω)`，
  故 `coeff_j P(t,S_N) → 0`；
* **求值传递**：`Σ_j coeff_j(P(t,S_N))·c^j = (P(t,S_N))(c)`，
  而 `P(t,S_N)` 作为 `t` 的多项式在 `c` 处取值只依赖 `S_N(c)`；
* **连续性**：`S_N(c) → 0` 推出 `(P(t,S_N))(c) → (P(t,0))(c) = P.coeff 0 (c)`。

配合上一块的一致系数界与 `tendsto_eval_zero_of_coeff_bound`，即得
“`P(t,Ω)=0` ⇒ `P.coeff 0` 在每个 `θ^{2^i}` 处取零”。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter Polynomial
open scoped Topology WithZeroTopology

/-! ## 系数稳定性 -/

/-- **单项系数稳定**：`j ≤ N` 时 `C(t)·S_N^k` 与 `C(t)·Ω^k` 的第 `j` 个系数相同。 -/
theorem coeff_coe_mul_pow_trunc_eq (C : Polynomial KInf) (N k j : ℕ) (hN : j ≤ N) :
    PowerSeries.coeff j ((C : PowerSeries KInf) * omegaTrunc N ^ k)
      = PowerSeries.coeff j ((C : PowerSeries KInf) * omegaSeries ^ k) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [coeff_omegaTrunc_pow_eq (N := N) (k := k) (a := x.2) (by omega)]

/-- **系数稳定**：`j ≤ N` 时 `coeff_j P(t,S_N) = coeff_j P(t,Ω)`。 -/
theorem coeff_polySubst_trunc_eq (P : Polynomial (Polynomial KInf)) {N j : ℕ} (hN : j ≤ N) :
    PowerSeries.coeff j (polySubst P (omegaTrunc N))
      = PowerSeries.coeff j (polySubst P omegaSeries) := by
  rw [polySubst, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [polySubst, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using
    coeff_coe_mul_pow_trunc_eq (P.coeff k) N k j hN

/-- **截断系数趋于零**：若 `P(t,Ω)=0`，则每个 `coeff_j P(t,S_N)` 最终为零。 -/
theorem tendsto_coeff_polySubst_trunc (P : Polynomial (Polynomial KInf))
    (hP : polySubst P omegaSeries = 0) (j : ℕ) :
    Tendsto (fun N => PowerSeries.coeff j (polySubst P (omegaTrunc N))) atTop (𝓝 0) := by
  have hev : (fun N => PowerSeries.coeff j (polySubst P (omegaTrunc N)))
      =ᶠ[atTop] fun _ => (0 : KInf) := by
    filter_upwards [Filter.eventually_atTop.mpr ⟨j, fun N hN => hN⟩] with N hN
    rw [coeff_polySubst_trunc_eq (P := P) hN, hP, map_zero]
  exact tendsto_const_nhds.congr' hev.symm

/-! ## 截断多项式的求值 -/

/-- **截断多项式求值等于部分和**：`(S_N)(c) = Σ_{j≤N} a_j·c^j`。 -/
theorem eval_omegaTruncPoly (N : ℕ) (c : KInf) :
    (omegaTruncPoly N).eval c = omegaEvalSumK c N := by
  rw [omegaTruncPoly, omegaEvalSumK, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- **截断在零点处的求值趋于零**：`(S_N)(θ^{2^i}) → 0`。 -/
theorem tendsto_eval_omegaTruncPoly_zero {i : ℕ} (hi1 : 1 ≤ i) :
    Tendsto (fun N => (omegaTruncPoly N).eval (thetaInf ^ (2 ^ i))) atTop (𝓝 0) := by
  have h := tendsto_omegaEvalSumK_zero hi1
  simpa only [eval_omegaTruncPoly] using h

/-! ## 求值关于内层多项式的连续性 -/

/-- **二重求值展开**：`(P.eval q)(c) = Σ_{k∈supp P} (P.coeff k)(c)·(q(c))^k`。 -/
theorem eval_eval_eq_sum (P : Polynomial (Polynomial KInf)) (q : Polynomial KInf) (c : KInf) :
    (P.eval q).eval c
      = ∑ k ∈ P.support, (P.coeff k).eval c * (q.eval c) ^ k := by
  have h1 : P.eval q = ∑ k ∈ P.support, P.coeff k * q ^ k := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [h1, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.eval_mul, Polynomial.eval_pow]

/-- 有限和极限（逐项收敛）。 -/
theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → KInf} {a : ι → KInf}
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
theorem tendsto_eval_eval_zero (P : Polynomial (Polynomial KInf)) (q : ℕ → Polynomial KInf)
    (c : KInf) (hq : Tendsto (fun N => (q N).eval c) atTop (𝓝 0)) :
    Tendsto (fun N => (P.eval (q N)).eval c) atTop (𝓝 ((P.coeff 0).eval c)) := by
  have hterm : ∀ k ∈ P.support,
      Tendsto (fun N => (P.coeff k).eval c * ((q N).eval c) ^ k) atTop
        (𝓝 (if k = 0 then (P.coeff 0).eval c else 0)) := by
    intro k _
    by_cases hk0 : k = 0
    · subst hk0
      simpa using tendsto_const_nhds
    · have hpow : Tendsto (fun N => ((q N).eval c) ^ k) atTop (𝓝 (0 : KInf)) := by
        simpa [zero_pow hk0] using hq.pow k
      have h := hpow.const_mul ((P.coeff k).eval c)
      simpa [hk0] using h
  have hsum : Tendsto (fun N => ∑ k ∈ P.support,
      (P.coeff k).eval c * ((q N).eval c) ^ k) atTop
      (𝓝 (∑ k ∈ P.support, if k = 0 then (P.coeff 0).eval c else 0)) :=
    tendsto_sum_finset P.support hterm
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
  exact hsum.congr fun N => (eval_eval_eq_sum P (q N) c).symm

end Omega
end Positive
end FormalDerivativeSchanuel
