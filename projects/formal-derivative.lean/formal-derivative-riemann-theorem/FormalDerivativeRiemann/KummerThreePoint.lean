import FormalDerivativeRiemann.KummerPointBridge
import FormalDerivativeRiemann.OddCharEuler

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三点覆盖 `y^m = x(x−1)`：L 因子的线性化（逻辑块 K1）

对 `D = X(X−1)`（`Belyi` 型三次覆盖的仿射模型），扭特征的 Euler 系数满足
`kummerRes φ D f = φ(f(0)·f(1))`（`f` 首一），于是 `n ≥ 2` 时

`A_n(φ) = Σ_{deg f = n, f 首一} φ(f(0))φ(f(1)) = 0`

（对 `f` 的 `X^{n−1}` 系数作平移 `c`，`φ(f(1)+c)` 关于 `c` 的和为零）。
因此每个**非平凡** `φ` 的 L 级数只有常数项与一次项：

`L(φ,u) = 1 + A_1(φ)u`，`A_1(φ) = Σ_c φ(c(c−1))`。

配套的「幂和」形式：Euler 系数 `B_n(φ)` 满足
`B_1 = A_1`、`B_{n+1} = −A_1·B_n`，即 `B_n(φ) = −(−A_1(φ))^n`。
由 G5a，`B_n(φ)` 恰为 `F_{q^n}` 上的迹和，故每层的平方根界
`|B_n| = |A_1|^n = q^{n/2}` 是**精确**的（`|A_1| = |J| = √q` 见后续块）。

本文件只做代数部分（不涉及 zeta 函数）；下一步（K2）把它们装配成
`Z_C(u) = ∏_{φ≠1}(1 + A_1(φ)u) / ((1−u)(1−qu))` 与 RH。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {m : ℕ}

/-! ## 结式读数：`Res(f, X(X−1)) = f(0)·f(1)` -/

/-- **三点模的结式**：首一 `f` 满足 `Res(f, X(X−1)) = f(0)·f(1)`。 -/
theorem resultant_x_mul_x_sub_one (f : k[X]) (hf : f.Monic) :
    f.resultant (X * (X - 1)) = f.eval 0 * f.eval 1 := by
  classical
  have hprod : (X * (X - 1) : k[X]) = ∏ i ∈ ({0, 1} : Finset k), (X - C i) := by
    rw [Finset.prod_insert (by simp), Finset.prod_singleton]
    simp
  rw [hprod]
  rw [resultant_prod_right ({0, 1} : Finset k) f (fun i => X - C i) f.natDegree le_rfl
    (by simp)]
  rw [Finset.prod_insert (by simp : (0 : k) ∉ ({1} : Finset k)), Finset.prod_singleton]
  rw [natDegree_X_sub_C, natDegree_X_sub_C,
    resultant_X_sub_C_right (f := f) (m := f.natDegree) (r := 0) le_rfl,
    resultant_X_sub_C_right (f := f) (m := f.natDegree) (r := 1) le_rfl]
  have h : ((-1 : k) ^ f.natDegree) * ((-1 : k) ^ f.natDegree) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc ((-1 : k) ^ f.natDegree * f.eval 0) * ((-1 : k) ^ f.natDegree * f.eval 1)
      = (((-1 : k) ^ f.natDegree) * ((-1 : k) ^ f.natDegree)) * (f.eval 0 * f.eval 1) := by
        ring
    _ = f.eval 0 * f.eval 1 := by rw [h, one_mul]

/-- 三点模的扭特征读数：`kummerRes φ D f = φ(f(0))·φ(f(1))`。 -/
theorem kummerRes_threePoint (φ : MulChar kˣ ℂ) {f : k[X]} (hf : f.Monic) :
    kummerRes φ (X * (X - 1)) f
      = kummerChar φ (f.eval 0) * kummerChar φ (f.eval 1) := by
  unfold kummerRes
  rw [resultant_x_mul_x_sub_one f hf, map_mul]

/-! ## 平移不变性与 `A_n` 消失 -/

/-- 首一 `n` 次多项式加上低次项 `C c * X^(n−1)` 仍首一 `n` 次。 -/
theorem monicFinsetQ_add_low {n : ℕ} (hn : 1 ≤ n) (c : k) {g : k[X]}
    (hg : g ∈ monicFinsetQ (k := k) n) :
    g + C c * X ^ (n - 1) ∈ monicFinsetQ (k := k) n := by
  obtain ⟨hgm, hgd⟩ := mem_monicFinsetQ.mp hg
  refine mem_monicFinsetQ.mpr ⟨?_, ?_⟩
  · refine Monic.add_of_left hgm ?_
    have h1 : degree (C c * X ^ (n - 1) : k[X]) ≤ ((n - 1 : ℕ) : WithBot ℕ) :=
      degree_C_mul_X_pow_le _ _
    have hlt : n - 1 < n := by omega
    have h2 : ((n - 1 : ℕ) : WithBot ℕ) < ((n : ℕ) : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr hlt
    calc degree (C c * X ^ (n - 1) : k[X]) ≤ ((n - 1 : ℕ) : WithBot ℕ) := h1
      _ < ((n : ℕ) : WithBot ℕ) := h2
      _ = degree g := by rw [degree_eq_natDegree hgm.ne_zero, hgd]
  · have hq : (C c * X ^ (n - 1) : k[X]).natDegree < g.natDegree := by
      rw [hgd]
      have h : (C c * X ^ (n - 1) : k[X]).natDegree ≤ n - 1 :=
        natDegree_C_mul_X_pow_le _ _
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt hq, hgd]

/-- **Euler 系数消失**：非平凡扭特征在三点模上满足 `A_n = 0`（`n ≥ 2`）。 -/
theorem AQ_threePoint_eq_zero (φ : MulChar kˣ ℂ) (hφ : φ ≠ 1) {n : ℕ} (hn : 2 ≤ n) :
    AQ (kummerRes φ (X * (X - 1))) n = 0 := by
  classical
  -- 零延拓仍非平凡
  have hkne : (kummerChar φ : MulChar k ℂ) ≠ 1 := by
    intro h
    apply hφ
    apply MulChar.ext'
    intro a
    have := congrArg (fun χ : MulChar k ℂ => χ (a : k)) h
    rw [kummerChar_apply_unit] at this
    rw [this,
      MulChar.one_apply (R := k) (R' := ℂ) (x := (a : k)) ⟨a, rfl⟩,
      MulChar.one_apply (R := kˣ) (R' := ℂ) (x := a)
        (isUnit_iff_exists_inv.mpr ⟨a⁻¹, mul_inv_cancel a⟩)]
  have hAQ : AQ (kummerRes φ (X * (X - 1))) n
      = ∑ f ∈ monicFinsetQ (k := k) n,
          kummerChar φ (f.eval 0) * kummerChar φ (f.eval 1) := by
    rw [AQ]
    refine Finset.sum_congr rfl (fun f hf => ?_)
    exact kummerRes_threePoint φ (mem_monicFinsetQ.mp hf).1
  rw [hAQ]
  -- 平移不变性：Σ_f φ(f0)φ(f1−c) = Σ_f φ(f0)φ(f1)
  have hshift : ∀ c : k,
      (∑ f ∈ monicFinsetQ (k := k) n,
          kummerChar φ (f.eval 0) * kummerChar φ (f.eval 1 - c))
        = ∑ f ∈ monicFinsetQ (k := k) n,
            kummerChar φ (f.eval 0) * kummerChar φ (f.eval 1) := by
    intro c
    have hset : (monicFinsetQ (k := k) n).image (fun f => f + C c * X ^ (n - 1))
        = monicFinsetQ (k := k) n := by
      ext f
      rw [Finset.mem_image]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact monicFinsetQ_add_low (by omega) c hg
      · intro hf
        refine ⟨f + C (-c) * X ^ (n - 1), monicFinsetQ_add_low (by omega) (-c) hf, ?_⟩
        rw [map_neg]
        ring
    have hinj : ∀ a ∈ monicFinsetQ (k := k) n, ∀ b ∈ monicFinsetQ (k := k) n,
        a + C c * X ^ (n - 1) = b + C c * X ^ (n - 1) → a = b :=
      fun a _ b _ h => add_right_cancel h
    calc (∑ f ∈ monicFinsetQ (k := k) n,
          kummerChar φ (f.eval 0) * kummerChar φ (f.eval 1 - c))
        = ∑ f ∈ (monicFinsetQ (k := k) n).image (fun f => f + C c * X ^ (n - 1)),
            kummerChar φ (f.eval 0) * kummerChar φ (f.eval 1 - c) := by rw [hset]
      _ = ∑ f ∈ monicFinsetQ (k := k) n,
            kummerChar φ ((f + C c * X ^ (n - 1)).eval 0)
              * kummerChar φ ((f + C c * X ^ (n - 1)).eval 1 - c) := by
            rw [Finset.sum_image hinj]
      _ = ∑ f ∈ monicFinsetQ (k := k) n,
            kummerChar φ (f.eval 0) * kummerChar φ (f.eval 1) := by
            refine Finset.sum_congr rfl (fun f _ => ?_)
            have h0 : 0 < n - 1 := by omega
            have hz0 : (f + C c * X ^ (n - 1)).eval 0 = f.eval 0 := by
              simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
              rw [zero_pow h0.ne', mul_zero, add_zero]
            have hz1 : (f + C c * X ^ (n - 1)).eval 1 = f.eval 1 + c := by
              simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, one_pow, mul_one]
            rw [hz0, hz1, add_sub_cancel_right]
  -- 对 c 求和
  have h1 : (∑ c : k, ∑ f ∈ monicFinsetQ (k := k) n,
        kummerChar φ (f.eval 0) * kummerChar φ (f.eval 1 - c))
      = (Fintype.card k : ℂ) * (∑ f ∈ monicFinsetQ (k := k) n,
          kummerChar φ (f.eval 0) * kummerChar φ (f.eval 1)) := by
    rw [Finset.sum_congr rfl (fun c _ => hshift c)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : (∑ c : k, ∑ f ∈ monicFinsetQ (k := k) n,
        kummerChar φ (f.eval 0) * kummerChar φ (f.eval 1 - c)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun f _ => ?_)
    rw [← Finset.mul_sum]
    have hz : (∑ c : k, kummerChar φ (f.eval 1 - c)) = 0 := by
      have hc : (∑ c : k, kummerChar φ (f.eval 1 - c)) = ∑ y : k, kummerChar φ y :=
        Fintype.sum_equiv (Equiv.subLeft (f.eval 1))
          (fun c : k => kummerChar φ (f.eval 1 - c)) (fun y : k => kummerChar φ y)
          (fun c => rfl)
      exact hc.trans (MulChar.sum_eq_zero_of_ne_one hkne)
    rw [hz, mul_zero]
  have hzero : (Fintype.card k : ℂ) * (∑ f ∈ monicFinsetQ (k := k) n,
        kummerChar φ (f.eval 0) * kummerChar φ (f.eval 1)) = 0 := by
    rw [← h1, h2]
  exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

/-! ## 幂和形式：`B_n(φ) = −(−A_1(φ))^n` -/

/-- `A_0 = χ(1) = 1`。 -/
theorem AQ_zero (χ : k[X] → ℂ) (h1 : χ 1 = 1) : AQ χ 0 = 1 := by
  classical
  rw [AQ, monicFinsetQ, Finset.sum_image (fun a _ b _ h => monicOfG_injective 0 h)]
  simp [monicOfG, h1]

/-- **Euler 系数的幂和形式**：`A_0 = 1`、`A_1 = a`、`A_n = 0 (n ≥ 2)` 时
`B_n = −(−a)^n`（`n ≥ 1`）。 -/
theorem BQ_of_AQ_zero (χ : k[X] → ℂ) (hχ1 : χ 1 = 1)
    (hχmul : ∀ P Q : k[X], χ (P * Q) = χ P * χ Q) {a : ℂ} (hA1 : AQ χ 1 = a)
    (hA : ∀ n : ℕ, 2 ≤ n → AQ χ n = 0) :
    ∀ n : ℕ, 1 ≤ n → BQ χ n = -(-a)^n := by
  classical
  have hA0 : AQ χ 0 = 1 := AQ_zero χ hχ1
  -- 关键递推：对 n ≥ 2，`B_n = −a·B_{n-1}`
  have hstep : ∀ n : ℕ, 2 ≤ n → BQ χ n = -a * BQ χ (n - 1) := by
    intro n hn
    have hrec := double_countingQ hχ1 hχmul n (by omega)
    rw [hA n hn, mul_zero] at hrec
    -- 拆出 j = n 与 j = n−1，其余项因 A 消失为零
    have hmem_n : n ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      exact ⟨by omega, le_rfl⟩
    rw [← Finset.add_sum_erase (Finset.Icc 1 n) (fun j => BQ χ j * AQ χ (n - j))
      hmem_n] at hrec
    have hmem_n1 : n - 1 ∈ (Finset.Icc 1 n).erase n := by
      rw [Finset.mem_erase, Finset.mem_Icc]
      exact ⟨by omega, by omega, by omega⟩
    rw [← Finset.add_sum_erase ((Finset.Icc 1 n).erase n)
      (fun j => BQ χ j * AQ χ (n - j)) hmem_n1] at hrec
    have hrest : (∑ j ∈ ((Finset.Icc 1 n).erase n).erase (n - 1),
        BQ χ j * AQ χ (n - j)) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_Icc] at hj
      obtain ⟨hjn, hjn1, h1j, hjnle⟩ := hj
      have hge : 2 ≤ n - j := by omega
      rw [hA (n - j) hge, mul_zero]
    rw [hrest, add_zero] at hrec
    rw [show n - n = 0 from by omega, hA0, mul_one,
      show n - (n - 1) = 1 from by omega, hA1] at hrec
    rw [neg_mul, eq_neg_iff_add_eq_zero, mul_comm]
    exact hrec.symm
  -- 主归纳
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      -- n = 0：B_1 = A_1
      have hrec := double_countingQ hχ1 hχmul 1 (by omega)
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul,
        Nat.sub_self, hA0, mul_one] at hrec
      show BQ χ 1 = -(-a)^1
      rw [← hrec, hA1]
      ring
    · -- n ≥ 1：用 hstep
      rw [hstep (n + 1) (by omega)]
      rw [show n + 1 - 1 = n from by omega]
      rw [ih (by omega), pow_succ]
      ring

end Kummer
end FormalDerivativeRiemann
