import FormalDerivativeSchanuel.Positive.CarlitzEvalGenFuncEq
import FormalDerivativeSchanuel.Positive.OmegaEvalGen
import FormalDerivativeSchanuel.Positive.CarlitzLogGen

/-!
# Carlitz 指数与对数在单位球上的切性（25 号 · 下一层·复合逆的前置）

在 `k∞ = F((u))`、`q = #F` 上：

* `e_C(0) = 0`、`e_C(−z) = −e_C(z)`；
* **切性**：`v(z) = exp m`、`m ≤ 1`、`z ≠ 0` 时
  `v(e_C(z) − z) < v(z)`，且 `log_C` 的同型结论 `v(log_C(z) − z) < v(z)`；
* **非零性**：单位球内非零元在 `e_C`、`log_C` 下仍非零；
* **单射性**：在 `F_p`-线性（加法）下，`e_C` 在单位球 `v(a−b) ≤ exp 1` 上单射。

这些是「复合逆 `e_C(log_C z) = z`」与 Schanuel 型核/单射论证的前置。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- `e_C(0) = 0`。 -/
theorem expCarlitzEvalG_zero : expCarlitzEvalG F 0 = 0 := by
  unfold expCarlitzEvalG
  have hzero : (fun n : ℕ =>
      (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹ * (0 : LaurentSeries F) ^ (Fintype.card F ^ n))
      = fun _ => (0 : LaurentSeries F) := by
    funext n
    rw [zero_pow (pow_pos (by have := two_le_card F; omega) n).ne', mul_zero]
  rw [hzero]
  exact tsum_zero

/-- `e_C(−z) = −e_C(z)`（由加性）。 -/
theorem expCarlitzEvalG_neg (p f : ℕ) [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ f) (z : LaurentSeries F) :
    expCarlitzEvalG F (-z) = -expCarlitzEvalG F z := by
  have h := expCarlitzEvalG_add F p f hcard z (-z)
  rw [add_neg_cancel, expCarlitzEvalG_zero] at h
  exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h.symm)

/-- **`e_C` 的切性**：`v(e_C(z) − z) < v(z)`（`v(z) = exp m`，`m ≤ 1`，`z ≠ 0`）。 -/
theorem v_expCarlitzEvalG_sub_self_lt {z : LaurentSeries F} {m : ℤ}
    (hz : z ≠ 0) (hm : Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)))
    (hm1 : m ≤ 1) :
    Valued.v (expCarlitzEvalG F z - z) < Valued.v z := by
  have hsum := summable_expCarlitzEvalG F z
  have hshift : Summable (fun n : ℕ =>
      (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n + 1))⁻¹
        * z ^ (Fintype.card F ^ (n + 1))) :=
    (summable_nat_add_iff 1).mpr hsum
  have he : expCarlitzEvalG F z - z
      = ∑' n : ℕ, (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n + 1))⁻¹
          * z ^ (Fintype.card F ^ (n + 1)) := by
    unfold expCarlitzEvalG
    rw [Summable.tsum_eq_zero_add hsum]
    have h0 : (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) 0)⁻¹
        * z ^ (Fintype.card F ^ 0) = z := by
      rw [CarlitzGen.carlitzDGen_zero, inv_one, one_mul, pow_zero]; simp
    rw [h0]
    ring
  rw [he, hm]
  refine v_tsum_lt_of_ltG F hshift (WithZero.exp_ne_zero (a := m)) fun n => ?_
  rw [v_expCarlitzEvalG_term F hz hm (n + 1), WithZero.exp_lt_exp]
  have hq2 : (2 : ℤ) ≤ ((Fintype.card F ^ (n + 1) : ℕ) : ℤ) := by
    have h1 : (2 : ℕ) ^ (n + 1) ≤ Fintype.card F ^ (n + 1) :=
      pow_le_pow_left₀ (by norm_num) (two_le_card F) (n + 1)
    have h2 : 2 ≤ (2 : ℕ) ^ (n + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast le_trans h2 h1
  have hle : m - (((n + 1 : ℕ)) : ℤ) ≤ m - 1 := by
    have : (1 : ℤ) ≤ (((n + 1 : ℕ)) : ℤ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    linarith
  have hneg : m - (((n + 1 : ℕ)) : ℤ) ≤ 0 := by
    have : (1 : ℤ) ≤ (((n + 1 : ℕ)) : ℤ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    linarith
  have step : (m - (((n + 1 : ℕ)) : ℤ)) * ((Fintype.card F ^ (n + 1) : ℕ) : ℤ)
      ≤ (m - (((n + 1 : ℕ)) : ℤ)) * 2 :=
    mul_le_mul_of_nonpos_left hq2 hneg
  nlinarith

/-- **`e_C` 在单位球内不为零**。 -/
theorem expCarlitzEvalG_ne_zero_of_mem_ball {z : LaurentSeries F} {m : ℤ}
    (hz : z ≠ 0) (hm : Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)))
    (hm1 : m ≤ 1) : expCarlitzEvalG F z ≠ 0 := by
  intro h
  have hlt := v_expCarlitzEvalG_sub_self_lt F hz hm hm1
  rw [h, zero_sub, Valuation.map_neg, hm] at hlt
  exact lt_irrefl _ hlt

/-- **`e_C` 在单位球上单射**：`v(a−b) ≤ exp 1` 且 `e_C a = e_C b` ⇒ `a = b`。 -/
theorem expCarlitzEvalG_injOn_ball (p f : ℕ) [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ f) {a b : LaurentSeries F}
    (hball : Valued.v (a - b) ≤ WithZero.exp 1)
    (h : expCarlitzEvalG F a = expCarlitzEvalG F b) : a = b := by
  by_contra hne
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hvne : Valued.v (a - b) ≠ 0 := by
    intro h0
    exact hd ((Valuation.zero_iff _).mp h0)
  obtain ⟨m, hm⟩ : ∃ m : ℤ,
      Valued.v (a - b) = (WithZero.exp m : WithZero (Multiplicative ℤ)) :=
    ⟨WithZero.log (Valued.v (a - b)), (WithZero.exp_log hvne).symm⟩
  have hm1 : m ≤ 1 := by
    rw [hm] at hball
    exact WithZero.exp_le_exp.mp hball
  have hzero : expCarlitzEvalG F (a - b) = 0 := by
    rw [sub_eq_add_neg, expCarlitzEvalG_add F p f hcard a (-b),
      expCarlitzEvalG_neg F p f hcard b, h]
    ring
  exact expCarlitzEvalG_ne_zero_of_mem_ball F hd hm hm1 hzero

/-- **`log_C` 的切性**：`v(log_C(z) − z) < v(z)`（`v(z) = exp m`，`m ≤ 1`，`z ≠ 0`）。 -/
theorem v_logCarlitzEval_sub_self_lt {z : LaurentSeries F} {m : ℤ}
    (hz : z ≠ 0) (hm : Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)))
    (hm1 : m ≤ 1) :
    Valued.v (logCarlitzEval F z - z) < Valued.v z := by
  have hsum := summable_logCarlitzEval F hm hm1
  have hshift : Summable (fun n : ℕ =>
      z ^ (Fintype.card F ^ (n + 1)) * (carlitzLGen F (n + 1))⁻¹) :=
    (summable_nat_add_iff 1).mpr hsum
  have he : logCarlitzEval F z - z
      = ∑' n : ℕ, z ^ (Fintype.card F ^ (n + 1)) * (carlitzLGen F (n + 1))⁻¹ := by
    unfold logCarlitzEval
    rw [Summable.tsum_eq_zero_add hsum]
    have h0 : z ^ (Fintype.card F ^ 0) * (carlitzLGen F 0)⁻¹ = z := by
      rw [carlitzLGen_zero, inv_one, mul_one, pow_zero]; simp
    rw [h0]
    ring
  rw [he, hm]
  refine v_tsum_lt_of_ltG F hshift (WithZero.exp_ne_zero (a := m)) fun n => ?_
  have hzq : z ^ (Fintype.card F ^ (n + 1)) ≠ 0 := pow_ne_zero _ hz
  rw [Valuation.map_mul, map_pow, hm, map_inv₀, v_carlitzLGen, ← WithZero.exp_nsmul,
    ← WithZero.exp_neg, withZero_exp_mul, WithZero.exp_lt_exp]
  rw [nsmul_eq_mul, Nat.cast_pow]
  -- 目标：`↑q^{n+1}·m − geomSum(n+1) < m`
  set Q : ℤ := ((Fintype.card F : ℕ) : ℤ) ^ (n + 1) with hQ
  have hgeom : Q ≤ ((geomSum F (n + 1) : ℕ) : ℤ) := by
    have h1 : ((Fintype.card F ^ (n + 1) : ℕ) : ℤ) ≤ ((geomSum F (n + 1) : ℕ) : ℤ) := by
      have h2 : Fintype.card F ^ (n + 1) ≤ geomSum F (n + 1) := by
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (n + 1) ≠ 0)
        rw [hm', geomSum_succ]
        exact Nat.le_add_left _ _
      exact_mod_cast h2
    rwa [Nat.cast_pow] at h1
  have hq2 : (2 : ℤ) ≤ Q := by
    rw [hQ]
    have h1 : (2 : ℕ) ^ (n + 1) ≤ Fintype.card F ^ (n + 1) :=
      pow_le_pow_left₀ (by norm_num) (two_le_card F) (n + 1)
    have h2 : 2 ≤ (2 : ℕ) ^ (n + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : ((2 : ℕ) ^ (n + 1) : ℤ) ≤ ((Fintype.card F ^ (n + 1) : ℕ) : ℤ) := by
      exact_mod_cast h1
    have h2' : (2 : ℤ) ≤ ((2 : ℕ) ^ (n + 1) : ℤ) := by exact_mod_cast h2
    push_cast at h3 h2'
    linarith
  have hstep : (m - 1) * Q < m := by
    have h1 : (m - 1) * Q ≤ (m - 1) * 2 :=
      mul_le_mul_of_nonpos_left hq2 (by linarith)
    linarith
  have hstep2 : m * Q - ((geomSum F (n + 1) : ℕ) : ℤ) ≤ (m - 1) * Q := by
    nlinarith [hgeom]
  linarith

/-- **`log_C` 在单位球内不为零**。 -/
theorem logCarlitzEval_ne_zero_of_mem_ball {z : LaurentSeries F} {m : ℤ}
    (hz : z ≠ 0) (hm : Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)))
    (hm1 : m ≤ 1) : logCarlitzEval F z ≠ 0 := by
  intro h
  have hlt := v_logCarlitzEval_sub_self_lt F hz hm hm1
  rw [h, zero_sub, Valuation.map_neg, hm] at hlt
  exact lt_irrefl _ hlt

end OmegaGen
end Positive
end FormalDerivativeSchanuel
