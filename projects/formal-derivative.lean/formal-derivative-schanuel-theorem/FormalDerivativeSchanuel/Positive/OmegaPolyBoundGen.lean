import FormalDerivativeSchanuel.Positive.OmegaTruncPowGen

/-!
# 一般有限域上 `P(t, S_N)` 的一致系数界（25 号 · 「验收按所有 q」）

对 `P ∈ k∞[t][Y]` 与截断 `S_N = Σ_{j≤N} a_j t^j`，证明对 `N` 一致的界

`v(coeff_j P(t,S_N)) ≤ exp(C_P − q^{⌊j/d⌋})`，`d = deg_Y P + 1`，

其中 `C_P = log sup v(P 的系数) + deg_Y P + q^{polyDegSup}`。

* `k ≥ 1` 项用 `v(coeff_j (S_N^k)) ≤ exp(k − q^{⌊j/k⌋})` 与系数界 `exp A`；
* 下标移位 `q^{⌊(j−m)/k⌋} ≥ q^{⌊j/(k+1)⌋} − q^M`（`m ≤ M` 否则系数为零）；
* `k = 0` 项只剩 `C_0(t)`（次数 `≤ M`）。

这是 q=2 版 `Positive.OmegaPolyBound` 的一般化。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter Polynomial
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- 多项式替换 `P(t, Q)`（幂级数版本）。 -/
noncomputable def polySubstG (P : Polynomial (Polynomial (LaurentSeries F)))
    (Q : PowerSeries (LaurentSeries F)) : PowerSeries (LaurentSeries F) :=
  Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom Q P

/-- 系数赋值的有限上确界。 -/
noncomputable def polyCoeffValSupG (P : Polynomial (Polynomial (LaurentSeries F))) :
    WithZero (Multiplicative ℤ) :=
  P.support.sup fun k => (P.coeff k).support.sup fun m => Valued.v ((P.coeff k).coeff m)

/-- 系数多项式次数的上界。 -/
noncomputable def polyDegSupG (P : Polynomial (Polynomial (LaurentSeries F))) : ℕ :=
  P.support.sup fun k => (P.coeff k).natDegree

/-- 每个系数的赋值不超过有限上确界。 -/
theorem v_coeff_coeff_le_supG (P : Polynomial (Polynomial (LaurentSeries F))) (k m : ℕ) :
    Valued.v ((P.coeff k).coeff m) ≤ polyCoeffValSupG F P := by
  by_cases hk : k ∈ P.support
  · by_cases hm : (P.coeff k).coeff m = 0
    · rw [hm, map_zero]
      exact zero_le
    · have hmem : m ∈ (P.coeff k).support := (Polynomial.mem_support_iff).mpr hm
      refine le_trans (Finset.le_sup (f := fun m => Valued.v ((P.coeff k).coeff m)) hmem) ?_
      exact Finset.le_sup
        (f := fun k => (P.coeff k).support.sup fun m => Valued.v ((P.coeff k).coeff m)) hk
  · have hk0 : P.coeff k = 0 := by
      by_contra h
      exact hk ((Polynomial.mem_support_iff).mpr h)
    rw [hk0]
    simp

/-- 系数赋值的对数上界。 -/
theorem v_coeff_coeff_le_exp_log_supG (P : Polynomial (Polynomial (LaurentSeries F)))
    (k m : ℕ) :
    Valued.v ((P.coeff k).coeff m)
      ≤ WithZero.exp (WithZero.log (polyCoeffValSupG F P)) := by
  have h1 := v_coeff_coeff_le_supG F P k m
  rcases eq_or_ne (polyCoeffValSupG F P) 0 with h0 | h0
  · have hv0 : Valued.v ((P.coeff k).coeff m) = 0 := by
      rw [h0] at h1
      exact le_antisymm h1 zero_le
    rw [hv0, h0]
    exact zero_le
  · rw [WithZero.exp_log h0]
    exact h1

/-- 系数多项式的次数不超过上界。 -/
theorem natDegree_coeff_le_polyDegSupG {P : Polynomial (Polynomial (LaurentSeries F))}
    {k : ℕ} (hk : k ∈ P.support) : (P.coeff k).natDegree ≤ polyDegSupG F P :=
  Finset.le_sup (f := fun k => (P.coeff k).natDegree) hk

/-- **单项乘积的系数界**：`embed(C)·Q^k`（`k ≥ 1`）。 -/
theorem v_coeff_coe_mul_pow_le_q {C : Polynomial (LaurentSeries F)}
    {Q : PowerSeries (LaurentSeries F)} {k : ℕ} {Cq A : ℤ} {M : ℕ}
    (hC : ∀ m, Valued.v (C.coeff m) ≤ WithZero.exp A)
    (hM : C.natDegree ≤ M) (hk : 1 ≤ k)
    (hQ : ∀ j, Valued.v (PowerSeries.coeff j (Q ^ k))
      ≤ WithZero.exp (Cq - ((Fintype.card F : ℕ) : ℤ) ^ (j / k))) (j : ℕ) :
    Valued.v (PowerSeries.coeff j (Polynomial.coeToPowerSeries.ringHom C * Q ^ k))
      ≤ WithZero.exp (A + Cq - ((Fintype.card F : ℕ) : ℤ) ^ (j / (k + 1))
          + ((Fintype.card F : ℕ) : ℤ) ^ M) := by
  have hQ1 : (1 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by
    have h := two_le_card F
    exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) h)
  rw [Polynomial.coeToPowerSeries.ringHom_apply, PowerSeries.coeff_mul]
  refine v_sum_le_of_forall_intG F fun x hx => ?_
  have hxsum : x.1 + x.2 = j := (Finset.HasAntidiagonal.mem_antidiagonal).mp hx
  by_cases hxM : x.1 ≤ M
  · have hx2 : j - M ≤ x.2 := by omega
    have hkey : ((Fintype.card F : ℕ) : ℤ) ^ (j / (k + 1))
        ≤ ((Fintype.card F : ℕ) : ℤ) ^ ((j - M) / k) + ((Fintype.card F : ℕ) : ℤ) ^ M := by
      by_cases h : M ≤ j / (k + 1)
      · have hle : j / (k + 1) ≤ (j - M) / k := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
          have h1 : (j / (k + 1)) * (k + 1) ≤ j := Nat.div_mul_le_self j (k + 1)
          have h2 : (j / (k + 1)) * k + (j / (k + 1)) ≤ j := by nlinarith
          omega
        have hp := pow_le_pow_right₀ hQ1 hle
        have hpos : (0 : ℤ) < ((Fintype.card F : ℕ) : ℤ) ^ M := by positivity
        linarith
      · have hlt : j / (k + 1) < M := lt_of_not_ge h
        have hp := pow_le_pow_right₀ hQ1 (le_of_lt hlt)
        have hpos : (0 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) ^ ((j - M) / k) := by positivity
        linarith
    have hpow : ((Fintype.card F : ℕ) : ℤ) ^ ((j - M) / k)
        ≤ ((Fintype.card F : ℕ) : ℤ) ^ (x.2 / k) :=
      pow_le_pow_right₀ hQ1 (Nat.div_le_div_right hx2)
    simp only [Polynomial.coeff_coe, Valuation.map_mul]
    calc Valued.v (C.coeff x.1) * Valued.v (PowerSeries.coeff x.2 (Q ^ k))
        ≤ WithZero.exp A
            * WithZero.exp (Cq - ((Fintype.card F : ℕ) : ℤ) ^ (x.2 / k)) :=
          mul_le_mul (hC x.1) (hQ x.2) zero_le zero_le
      _ = WithZero.exp (A + (Cq - ((Fintype.card F : ℕ) : ℤ) ^ (x.2 / k))) :=
          withZero_exp_mul _ _
      _ ≤ WithZero.exp (A + Cq - ((Fintype.card F : ℕ) : ℤ) ^ (j / (k + 1))
            + ((Fintype.card F : ℕ) : ℤ) ^ M) := by
          rw [WithZero.exp_le_exp]
          linarith
  · have hcoeff0 : (↑C : PowerSeries (LaurentSeries F)).coeff x.1 = 0 := by
      rw [Polynomial.coeff_coe]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hcoeff0, zero_mul, map_zero]
    exact zero_le

/-- **`P(t,S_N)` 的一致系数界**：
`v(coeff_j P(t,S_N)) ≤ exp(log sup v + deg_Y P + q^{polyDegSup} − q^{⌊j/(deg_Y P+1)⌋})`。 -/
theorem v_coeff_polySubstG_le (P : Polynomial (Polynomial (LaurentSeries F))) (N j : ℕ) :
    Valued.v (PowerSeries.coeff j (polySubstG F P (omegaTruncG F N)))
      ≤ WithZero.exp (WithZero.log (polyCoeffValSupG F P) + (P.natDegree : ℤ)
          + ((Fintype.card F : ℕ) : ℤ) ^ (polyDegSupG F P)
          - ((Fintype.card F : ℕ) : ℤ) ^ (j / (P.natDegree + 1))) := by
  have hQ1 : (1 : ℤ) ≤ ((Fintype.card F : ℕ) : ℤ) := by
    have h := two_le_card F
    exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) h)
  rw [polySubstG, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
  refine v_sum_le_of_forall_intG F fun k hk => ?_
  by_cases hk0 : k = 0
  · subst hk0
    rw [pow_zero, mul_one, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
    by_cases hjM : j ≤ polyDegSupG F P
    · refine le_trans (v_coeff_coeff_le_exp_log_supG F P 0 j) ?_
      rw [WithZero.exp_le_exp]
      have hjdiv : j / (P.natDegree + 1) ≤ j := Nat.div_le_self j _
      have hp : ((Fintype.card F : ℕ) : ℤ) ^ (j / (P.natDegree + 1))
          ≤ ((Fintype.card F : ℕ) : ℤ) ^ (polyDegSupG F P) :=
        pow_le_pow_right₀ hQ1 (le_trans hjdiv hjM)
      linarith
    · have hdeg : (P.coeff 0).natDegree ≤ polyDegSupG F P :=
        natDegree_coeff_le_polyDegSupG F hk
      have h0 : (P.coeff 0).coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, map_zero]
      exact zero_le
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hkd : k ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
    have hdiv : j / (P.natDegree + 1) ≤ j / (k + 1) :=
      Nat.div_le_div_left (by omega : k + 1 ≤ P.natDegree + 1) (by omega : 0 < k + 1)
    have hterm := v_coeff_coe_mul_pow_le_q F (C := P.coeff k) (Q := omegaTruncG F N)
      (k := k) (Cq := (k : ℤ)) (A := WithZero.log (polyCoeffValSupG F P))
      (M := polyDegSupG F P)
      (fun m => v_coeff_coeff_le_exp_log_supG F P k m)
      (natDegree_coeff_le_polyDegSupG F hk) hk1
      (fun j => v_coeff_omegaTruncG_pow F N k hk1 j) j
    refine le_trans hterm ?_
    rw [WithZero.exp_le_exp]
    have hp : ((Fintype.card F : ℕ) : ℤ) ^ (j / (P.natDegree + 1))
        ≤ ((Fintype.card F : ℕ) : ℤ) ^ (j / (k + 1)) := pow_le_pow_right₀ hQ1 hdiv
    push_cast
    linarith

end OmegaGen
end Positive
end FormalDerivativeSchanuel
