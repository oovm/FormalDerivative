import FormalDerivativeSchanuel.Positive.OmegaGenValue
import FormalDerivativeSchanuel.Positive.CarlitzGen

/-!
# 一般素数幂 `q` 的 Carlitz 指数求值（25 号 · 「验收按所有 q」）

在 `k∞ = F((u))`（`F` 有限域，`q = #F`）上定义 `e_C(z) = Σ_n D_n⁻¹ z^{q^n}`，
其中 `D_n = CarlitzGen.carlitzDGen q θ`。本块交付：

* 逐项赋值：`v(θ^{q^m} − θ) = exp(q^m)`、`v(D_n) = exp(n·q^n)`；
* 逐项求值 `v(D_n⁻¹ z^{q^n}) = exp((m−n)q^n)`（`v z = exp m`）；
* 对一切 `z ∈ k∞` 的收敛性：`q ≥ 2` 时指数增长 `q^n` 最终战胜线性项 `(m−n)q^n`。

`tsum` 层函数方程 `e_C(θz) = θ·e_C(z) + e_C(z)^q` 需要 `q` 为素幂（Frobenius 加性），
在后续块 `CarlitzEvalGenFuncEq` 中装（假设 `Fintype.card F = p^f`）。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- `k∞ = F((u))` 是完备非阿基米德环。 -/
instance : NonarchimedeanRing (LaurentSeries F) :=
  (Valued.v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ))).subgroups_basis.nonarchimedean

/-- `v(θ^j) = exp j`。 -/
theorem v_thetaG_pow (j : ℕ) :
    Valued.v ((thetaG F) ^ j) = WithZero.exp (j : ℤ) := by
  rw [map_pow, v_thetaG F, ← WithZero.exp_nsmul]
  congr 1
  rw [nsmul_eq_mul, mul_one]

/-- **线性因子赋值**：`v(θ^{q^m} − θ) = exp(q^m)`（`m ≥ 1`）。 -/
theorem v_thetaG_pow_sub_theta (m : ℕ) (hm : 1 ≤ m) :
    Valued.v ((thetaG F) ^ (Fintype.card F ^ m) - thetaG F)
      = WithZero.exp (((Fintype.card F ^ m : ℕ) : ℤ)) := by
  have hq2 : 2 ≤ Fintype.card F := two_le_card F
  have hne : Valued.v ((thetaG F) ^ (Fintype.card F ^ m))
      ≠ Valued.v (-thetaG F) := by
    rw [v_thetaG_pow, Valuation.map_neg, v_thetaG F]
    intro h
    rw [WithZero.exp_inj] at h
    have hge : (2 : ℤ) ≤ ((Fintype.card F ^ m : ℕ) : ℤ) := by
      have h1 : Fintype.card F ≤ Fintype.card F ^ m := by
        calc Fintype.card F = Fintype.card F ^ 1 := (pow_one _).symm
          _ ≤ Fintype.card F ^ m := pow_le_pow_right₀ (by omega) hm
      exact_mod_cast le_trans hq2 h1
    linarith
  rw [sub_eq_add_neg, Valuation.map_add_of_distinct_val
      (v := (Valued.v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)))) hne,
    v_thetaG_pow, Valuation.map_neg, v_thetaG F]
  have h1 : (1 : ℤ) ≤ ((Fintype.card F ^ m : ℕ) : ℤ) := by
    have hq1 : 1 ≤ Fintype.card F := by omega
    exact_mod_cast Nat.one_le_pow m _ hq1
  rw [max_eq_left (WithZero.exp_le_exp.mpr h1)]

/-- **分母赋值**：`v(D_n) = exp(n·q^n)`。 -/
theorem v_carlitzDGen (n : ℕ) :
    Valued.v (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)
      = WithZero.exp ((n : ℤ) * ((Fintype.card F ^ n : ℕ) : ℤ)) := by
  induction n with
  | zero =>
      rw [CarlitzGen.carlitzDGen_zero, Valuation.map_one]
      norm_num
  | succ n ih =>
      rw [CarlitzGen.carlitzDGen_succ, map_mul, map_pow, ih,
        v_thetaG_pow_sub_theta F (n + 1) (by omega),
        ← WithZero.exp_nsmul, nsmul_eq_mul, withZero_exp_mul]
      congr 1
      push_cast
      rw [pow_succ]
      ring

/-- **Carlitz 指数在 `z` 处的值**（一般 `q`）：`e_C(z) = Σ_n D_n⁻¹ z^{q^n}`。 -/
noncomputable def expCarlitzEvalG (z : LaurentSeries F) : LaurentSeries F :=
  ∑' n : ℕ, (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
    * z ^ (Fintype.card F ^ n)

/-- **逐项赋值**：`v(D_n⁻¹·z^{q^n}) = exp((m−n)q^n)`（`v z = exp m`，`z ≠ 0`）。 -/
theorem v_expCarlitzEvalG_term {z : LaurentSeries F} (hz : z ≠ 0) {m : ℤ}
    (hm : Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ))) (n : ℕ) :
    Valued.v ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
        * z ^ (Fintype.card F ^ n))
      = WithZero.exp ((m - (n : ℤ)) * ((Fintype.card F ^ n : ℕ) : ℤ)) := by
  have hzpow : z ^ (Fintype.card F ^ n) ≠ 0 := pow_ne_zero _ hz
  rw [Valuation.map_mul, map_inv₀, map_pow, hm, v_carlitzDGen F n,
    ← WithZero.exp_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, withZero_exp_mul]
  congr 1
  ring

/-- **可和性**：对一切 `z ∈ k∞`，`Σ_n D_n⁻¹z^{q^n}` 可和。 -/
theorem summable_expCarlitzEvalG (z : LaurentSeries F) :
    Summable (fun n : ℕ => (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
      * z ^ (Fintype.card F ^ n)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hzero : (fun n : ℕ =>
        (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
          * (0 : LaurentSeries F) ^ (Fintype.card F ^ n)) = fun _ => (0 : LaurentSeries F) := by
      funext n
      rw [zero_pow (pow_pos (by have := two_le_card F; omega : 0 < Fintype.card F) n).ne',
        mul_zero]
    rw [hzero]
    exact summable_zero
  · obtain ⟨m, hm⟩ : ∃ m : ℤ,
        Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)) :=
      ⟨WithZero.log (Valued.v z),
        (WithZero.exp_log (by
          intro h
          exact hz ((Valuation.zero_iff (Valued.v : Valuation (LaurentSeries F) _)).mp h))).symm⟩
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
    apply FormalDerivativeSchanuel.Positive.Omega.tendsto_zero_of_valuation_tendsto
    rw [(WithZeroTopology.hasBasis_nhds_zero
      (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
    intro g hg
    obtain ⟨K, hK⟩ : ∃ K : ℤ, g = (WithZero.exp K : WithZero (Multiplicative ℤ)) :=
      ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
    have hev1 : ∀ᶠ n : ℕ in atTop, m + 1 ≤ (n : ℤ) := by
      by_cases hpos : 0 ≤ m + 1
      · refine Filter.eventually_atTop.mpr ⟨(m + 1).toNat + 1, fun n hn => ?_⟩
        have h1 : ((m + 1).toNat : ℤ) = m + 1 := Int.toNat_of_nonneg hpos
        have h2 : (((m + 1).toNat + 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
        push_cast at h2
        linarith
      · have hneg' : m + 1 < 0 := lt_of_not_ge hpos
        refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
        have h1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
        linarith
    have hev2 : ∀ᶠ n : ℕ in atTop, -((Fintype.card F ^ n : ℕ) : ℤ) < K := by
      by_cases hK0 : 0 ≤ K
      · exact Filter.Eventually.of_forall fun n => by
          have hpos : (0 : ℤ) < ((Fintype.card F ^ n : ℕ) : ℤ) := by
            have hq1 : 0 < Fintype.card F := by have := two_le_card F; omega
            exact_mod_cast pow_pos hq1 n
          linarith
      · have hKneg : K < 0 := by omega
        refine Filter.eventually_atTop.mpr ⟨(-K).toNat + 1, fun n hn => ?_⟩
        have hqge : 2 ^ n ≤ Fintype.card F ^ n :=
          pow_le_pow_left₀ (by norm_num) (two_le_card F) n
        have hlt : n < 2 ^ n := Nat.lt_two_pow_self
        have hn1 : ((-K).toNat : ℤ) + 1 ≤ (n : ℤ) := by
          have := hn
          exact_mod_cast this
        have htoNat : (-K : ℤ) ≤ ((-K).toNat : ℤ) := by
          rw [Int.toNat_of_nonneg (by linarith)]
        have hbig : (-K : ℤ) < ((Fintype.card F ^ n : ℕ) : ℤ) := by
          have h1 : ((2 ^ n : ℕ) : ℤ) ≤ ((Fintype.card F ^ n : ℕ) : ℤ) := by
            exact_mod_cast hqge
          have h2 : (n : ℤ) < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast hlt
          linarith
        linarith
    filter_upwards [hev1, hev2] with n h1 h2
    rw [hK, Set.mem_Iio, v_expCarlitzEvalG_term F hz hm n, WithZero.exp_lt_exp]
    have hmle : m - (n : ℤ) ≤ -1 := by linarith
    have hqpos : (0 : ℤ) < ((Fintype.card F ^ n : ℕ) : ℤ) := by positivity
    have hmul : (m - (n : ℤ)) * ((Fintype.card F ^ n : ℕ) : ℤ)
        ≤ -((Fintype.card F ^ n : ℕ) : ℤ) := by
      have := mul_le_mul_of_nonneg_right hmle (le_of_lt hqpos)
      simpa using this
    linarith

end OmegaGen
end Positive
end FormalDerivativeSchanuel
