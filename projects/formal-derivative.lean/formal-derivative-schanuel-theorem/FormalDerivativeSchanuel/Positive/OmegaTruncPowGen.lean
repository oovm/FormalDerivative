import FormalDerivativeSchanuel.Positive.OmegaZerosGen

/-!
# 一般有限域上 `Ω` 的截断与幂次系数界（25 号 · 「验收按所有 q」）

* 截断 `S_N(t) = Σ_{j≤N} a_j t^j`（`a_j = omegaCoeffG j`）的系数刻画与衰减
  `v(coeff_j S_N) ≤ exp(1 − q^j)`（`q = #F`）；
* 卷积下标的算术引理 `q^{a/k} + q^{j−a} ≥ q^{j/(k+1)}`（`a ≤ j`，`k ≥ 1`）；
* 一般系数界 `v(coeff_j g) ≤ exp(C0 − q^j)` 下 `v(coeff_j g^k) ≤ exp(C0·k − q^{⌊j/k⌋})`；
* 于是 `v(coeff_j (S_N^k)) ≤ exp(k − q^{⌊j/k⌋})`。

这是 q=2 版 `Positive.OmegaPolySubst/OmegaPow` 的一般化，
是多项式 `P(t,S_N)` 一致系数界与超越性论证的基础。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter Polynomial
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-! ## 卷积下标的算术引理 -/

/-- **卷积下标引理**：`q^{a/k} + q^{j−a} ≥ q^{j/(k+1)}`（`a ≤ j`，`k ≥ 1`）。 -/
theorem pow_div_add_pow_ge_q {j k a : ℕ} (hk : 1 ≤ k) (ha : a ≤ j) :
    ((Fintype.card F : ℕ) : ℤ) ^ (j / (k + 1))
      ≤ ((Fintype.card F : ℕ) : ℤ) ^ (a / k)
        + ((Fintype.card F : ℕ) : ℤ) ^ (j - a) := by
  have hQ : (1 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by
    have h := two_le_card F
    exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) h)
  by_cases h : j / (k + 1) ≤ a / k
  · have h1 : ((Fintype.card F : ℕ) : ℤ) ^ (j / (k + 1))
        ≤ ((Fintype.card F : ℕ) : ℤ) ^ (a / k) := pow_le_pow_right₀ hQ h
    have h2 : (0 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) ^ (j - a) := by positivity
    linarith
  · push_neg at h
    have hq : a / k < j / (k + 1) := h
    have hlt : a < (j / (k + 1)) * k := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mp hq
      simpa [mul_comm] using this
    have hmul : (j / (k + 1)) * (k + 1) ≤ j := Nat.div_mul_le_self j (k + 1)
    have hja : j / (k + 1) ≤ j - a := by
      have h1 : ((j / (k + 1)) : ℤ) * (k + 1) ≤ (j : ℤ) := by exact_mod_cast hmul
      have h2 : (a : ℤ) < ((j / (k + 1)) : ℤ) * k := by exact_mod_cast hlt
      have h3 : ((j / (k + 1)) : ℤ) ≤ (j : ℤ) - a := by nlinarith
      have h4 : ((j - a : ℕ) : ℤ) = (j : ℤ) - a := by rw [Nat.cast_sub ha]
      rw [← h4] at h3
      exact_mod_cast h3
    have h1 : ((Fintype.card F : ℕ) : ℤ) ^ (j / (k + 1))
        ≤ ((Fintype.card F : ℕ) : ℤ) ^ (j - a) := pow_le_pow_right₀ hQ hja
    have h2 : (0 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) ^ (a / k) := by positivity
    linarith

/-! ## 截断 `S_N` -/

/-- 截断 `S_N = Σ_{j≤N} a_j t^j`。 -/
noncomputable def omegaTruncG (N : ℕ) : PowerSeries (LaurentSeries F) :=
  ∑ j ∈ Finset.range (N + 1), PowerSeries.C (omegaCoeffG F j) * PowerSeries.X ^ j

/-- 截断系数（`j ≤ N`）。 -/
theorem coeff_omegaTruncG {N j : ℕ} (hj : j ≤ N) :
    PowerSeries.coeff j (omegaTruncG F N) = omegaCoeffG F j := by
  rw [omegaTruncG, map_sum, Finset.sum_eq_single j]
  · rw [PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
  · intro b _ hbj
    rw [PowerSeries.coeff_C_mul_X_pow, if_neg (Ne.symm hbj)]
  · intro hjnot
    exact absurd (Finset.mem_range.mpr (by omega)) hjnot

/-- 截断系数（`j > N`）。 -/
theorem coeff_omegaTruncG_eq_zero {N j : ℕ} (hj : N < j) :
    PowerSeries.coeff j (omegaTruncG F N) = 0 := by
  rw [omegaTruncG, map_sum]
  apply Finset.sum_eq_zero
  intro b hb
  rw [Finset.mem_range] at hb
  rw [PowerSeries.coeff_C_mul_X_pow, if_neg]
  omega

/-- **截断的系数界**：`v(coeff_j S_N) ≤ exp(1 − q^j)`。 -/
theorem v_coeff_omegaTruncG (N j : ℕ) :
    Valued.v (PowerSeries.coeff j (omegaTruncG F N))
      ≤ WithZero.exp ((1 : ℤ) - ((Fintype.card F : ℕ) : ℤ) ^ j) := by
  have hQ : (1 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by
    have h := two_le_card F
    exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) h)
  by_cases h : j ≤ N
  · rw [coeff_omegaTruncG F h]
    refine le_trans (v_omegaCoeffG_le F j) ?_
    rw [WithZero.exp_le_exp]
    -- `−geomSum j ≤ 1 − q^j`，即 `q^j ≤ geomSum j + 1`
    have hqj : ((Fintype.card F : ℕ) : ℤ) ^ j ≤ ((geomSum F j : ℕ) : ℤ) + 1 := by
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · subst hj0
        simp [geomSum]
      · have hgeom : Fintype.card F ^ j ≤ geomSum F j := by
          obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          rw [geomSum_succ]
          exact Nat.le_add_left _ _
        have h1 : ((Fintype.card F ^ j : ℕ) : ℤ) ≤ ((geomSum F j : ℕ) : ℤ) := by
          exact_mod_cast hgeom
        rw [Nat.cast_pow] at h1
        linarith
    linarith
  · rw [coeff_omegaTruncG_eq_zero F (by omega), map_zero]
    exact zero_le

/-! ## 一般系数界下的幂次衰减 -/

/-- **幂次系数衰减**：`v(coeff_j g) ≤ exp(C0 − q^j)` ⇒
`v(coeff_j (g^k)) ≤ exp(C0·k − q^{⌊j/k⌋})`。 -/
theorem v_coeff_pow_le_of_coeff_bound_q {g : PowerSeries (LaurentSeries F)} {C0 : ℤ}
    (hg : ∀ j, Valued.v (PowerSeries.coeff j g)
      ≤ WithZero.exp (C0 - ((Fintype.card F : ℕ) : ℤ) ^ j))
    (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    Valued.v (PowerSeries.coeff j (g ^ k))
      ≤ WithZero.exp (C0 * k - ((Fintype.card F : ℕ) : ℤ) ^ (j / k)) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        rw [pow_one, Nat.div_one]
        push_cast
        simpa using hg j
      · rw [pow_succ, PowerSeries.coeff_mul]
        refine v_sum_le_of_forall_intG F fun x hx => ?_
        have hxsum : x.1 + x.2 = j := (Finset.HasAntidiagonal.mem_antidiagonal).mp hx
        rw [Valuation.map_mul]
        have h1 : Valued.v (PowerSeries.coeff x.1 (g ^ k))
            ≤ WithZero.exp (C0 * k - ((Fintype.card F : ℕ) : ℤ) ^ (x.1 / k)) := ih hkpos x.1
        have h2 : Valued.v (PowerSeries.coeff x.2 g)
            ≤ WithZero.exp (C0 - ((Fintype.card F : ℕ) : ℤ) ^ x.2) := hg x.2
        calc Valued.v (PowerSeries.coeff x.1 (g ^ k)) * Valued.v (PowerSeries.coeff x.2 g)
            ≤ WithZero.exp (C0 * k - ((Fintype.card F : ℕ) : ℤ) ^ (x.1 / k))
              * WithZero.exp (C0 - ((Fintype.card F : ℕ) : ℤ) ^ x.2) :=
              mul_le_mul h1 h2 zero_le zero_le
          _ = WithZero.exp ((C0 * k - ((Fintype.card F : ℕ) : ℤ) ^ (x.1 / k))
                + (C0 - ((Fintype.card F : ℕ) : ℤ) ^ x.2)) := withZero_exp_mul _ _
          _ ≤ WithZero.exp (C0 * (k + 1)
                - ((Fintype.card F : ℕ) : ℤ) ^ (j / (k + 1))) := by
              rw [WithZero.exp_le_exp]
              have hx2 : x.2 = j - x.1 := by omega
              rw [hx2]
              have hx1 : x.1 ≤ j := by omega
              have hge := pow_div_add_pow_ge_q F (j := j) (k := k) (a := x.1) hkpos hx1
              push_cast
              linarith

/-- **截断幂的系数衰减**：`v(coeff_j (S_N^k)) ≤ exp(k − q^{⌊j/k⌋})`。 -/
theorem v_coeff_omegaTruncG_pow (N k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    Valued.v (PowerSeries.coeff j (omegaTruncG F N ^ k))
      ≤ WithZero.exp ((k : ℤ) - ((Fintype.card F : ℕ) : ℤ) ^ (j / k)) := by
  have h := v_coeff_pow_le_of_coeff_bound_q F (C0 := 1)
    (g := omegaTruncG F N) (fun m => v_coeff_omegaTruncG F N m) k hk j
  simpa using h

end OmegaGen
end Positive
end FormalDerivativeSchanuel
