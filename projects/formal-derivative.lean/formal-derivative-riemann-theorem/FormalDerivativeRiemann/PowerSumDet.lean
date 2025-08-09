import FormalDerivativeRiemann.LInverseRoots
import Mathlib.RingTheory.PowerSeries.Derivative

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 幂和决定 L 多项式

`LInverseRoots.Lprod_mul_Pser` 给出乘积形式 `L = ∏(1 − α u)` 的对数导数恒等式

`L · P = (card)·L − u·L′`，`P_j = Σ_α α^j`。

本文件把它反过来用：**满足同一恒等式（同一 `P`）、常数项为 `1` 的幂级数唯一**。
证明是逐系数递推

`n·L_n = −Σ_{k<n} L_k·P_{n−k}`（`n ≥ 1`）。

由此，两个 L 多项式若幂和相同则相等——块 B 用它把常域扩张上的
`A_{2g}` 与基域 `L` 多项式对齐。

* `coeff_mul_P_eq`：递推式本身；
* `eq_of_mul_P_eq`：幂和决定 L；
* `coeff_zero_Lprod`、`coeff_top_Lprod`：`∏(1 − α u)` 的常数项与首项系数；
* `coeff_Pser_map_pow`：把幂和的指标乘 `N`。
-/

namespace FormalDerivativeRiemann

open Polynomial PowerSeries Finset
open scoped BigOperators

/-! ## 递推式：幂和决定 L -/

/-- **L 多项式的系数递推**：由 `L·P = m·L − uL′` 与 `P_0 = m` 得
`n·L_n = −Σ_{k<n} L_k P_{n−k}`（`n ≥ 1`）。 -/
theorem coeff_mul_P_eq {L P : ℂ⟦X⟧} {m : ℕ} (hp0 : PowerSeries.coeff 0 P = (m : ℂ))
    (hid : L * P = PowerSeries.C (m : ℂ) * L - PowerSeries.X * (d⁄dX L)) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℂ) * PowerSeries.coeff n L
      = -∑ k ∈ Finset.range n, PowerSeries.coeff k L * PowerSeries.coeff (n - k) P := by
  have hco := congrArg (PowerSeries.coeff n) hid
  rw [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_C_mul] at hco
  have hX : PowerSeries.coeff n (PowerSeries.X * (d⁄dX L))
      = (n : ℂ) * PowerSeries.coeff n L := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring
  rw [hX] at hco
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i L * PowerSeries.coeff j P), Finset.sum_range_succ,
    Nat.sub_self, hp0] at hco
  have hgoal : (∑ k ∈ Finset.range n, PowerSeries.coeff k L * PowerSeries.coeff (n - k) P)
      + PowerSeries.coeff n L * (m : ℂ)
      = (m : ℂ) * PowerSeries.coeff n L - (n : ℂ) * PowerSeries.coeff n L := hco
  linear_combination hgoal

/-- **幂和决定 L**：常数项为 `1`、满足同一 `L·P = m·L − uL′` 的幂级数唯一。 -/
theorem eq_of_mul_P_eq {L₁ L₂ P : ℂ⟦X⟧} {m : ℕ}
    (h0₁ : PowerSeries.coeff 0 L₁ = 1) (h0₂ : PowerSeries.coeff 0 L₂ = 1)
    (hp0 : PowerSeries.coeff 0 P = (m : ℂ))
    (hid₁ : L₁ * P = PowerSeries.C (m : ℂ) * L₁ - PowerSeries.X * (d⁄dX L₁))
    (hid₂ : L₂ * P = PowerSeries.C (m : ℂ) * L₂ - PowerSeries.X * (d⁄dX L₂)) :
    L₁ = L₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, h0₁, h0₂]
    · have h1 := coeff_mul_P_eq hp0 hid₁ h
      have h2 := coeff_mul_P_eq hp0 hid₂ h
      have hsum : (∑ k ∈ Finset.range n, PowerSeries.coeff k L₁ * PowerSeries.coeff (n - k) P)
          = ∑ k ∈ Finset.range n, PowerSeries.coeff k L₂ * PowerSeries.coeff (n - k) P := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [ih k hk]
      rw [hsum] at h1
      have hn : (n : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.pos_iff_ne_zero.mp h)
      exact mul_left_cancel₀ hn (h1.trans h2.symm)

/-! ## 乘积形式 `∏(1 − α u)` 的系数 -/

/-- `∏_{α ∈ s}(1 − α X)`（多项式版本）。 -/
noncomputable def LprodP (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun a => 1 - Polynomial.C a * Polynomial.X).prod

theorem coe_LprodP (s : Multiset ℂ) : ((LprodP s : ℂ[X]) : ℂ⟦X⟧) = Lprod s :=
  coe_prod_one_sub s

theorem LprodP_cons (a : ℂ) (t : Multiset ℂ) :
    LprodP (a ::ₘ t) = (1 - Polynomial.C a * Polynomial.X) * LprodP t := by
  rw [LprodP, Multiset.map_cons, Multiset.prod_cons]
  rfl

theorem LprodP_zero : LprodP (0 : Multiset ℂ) = 1 := by
  simp [LprodP]

/-- `1 − aX` 的系数。 -/
theorem coeff_one_sub_C_mul_X (a : ℂ) (n : ℕ) :
    (1 - Polynomial.C a * Polynomial.X).coeff n = if n = 0 then 1 else if n = 1 then -a else 0 := by
  rw [Polynomial.C_mul_X_eq_monomial, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_monomial]
  rcases n with _ | _ | k <;> simp

theorem natDegree_one_sub_C_mul_X {a : ℂ} (ha : a ≠ 0) :
    (1 - Polynomial.C a * Polynomial.X).natDegree = 1 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_one_sub_C_mul_X]
    rcases m with _ | _ | k <;> simp_all
  · rw [coeff_one_sub_C_mul_X]
    simp [ha]

theorem leadingCoeff_one_sub_C_mul_X {a : ℂ} (ha : a ≠ 0) :
    (1 - Polynomial.C a * Polynomial.X).leadingCoeff = -a := by
  rw [Polynomial.leadingCoeff, natDegree_one_sub_C_mul_X ha, coeff_one_sub_C_mul_X]
  simp

theorem ne_zero_one_sub_C_mul_X {a : ℂ} (ha : a ≠ 0) :
    (1 - Polynomial.C a * Polynomial.X) ≠ 0 := by
  intro h0
  have h1 := natDegree_one_sub_C_mul_X ha
  rw [h0, Polynomial.natDegree_zero] at h1
  exact one_ne_zero h1.symm

/-- `∏_{α ∈ s}(1 − α X)` 非零（`α ≠ 0`）。 -/
theorem ne_zero_LprodP {s : Multiset ℂ} (h : ∀ a ∈ s, a ≠ 0) : LprodP s ≠ 0 := by
  induction s using Multiset.induction with
  | empty => rw [LprodP_zero]; exact one_ne_zero
  | cons a t ih =>
    have ha : a ≠ 0 := h a (Multiset.mem_cons_self a t)
    have ht : ∀ b ∈ t, b ≠ 0 := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    rw [LprodP_cons]
    exact mul_ne_zero (ne_zero_one_sub_C_mul_X ha) (ih ht)

/-- `∏_{α ∈ s}(1 − α X)` 的次数等于 `s.card`（`α ≠ 0`）。 -/
theorem natDegree_LprodP {s : Multiset ℂ} (h : ∀ a ∈ s, a ≠ 0) :
    (LprodP s).natDegree = s.card := by
  induction s using Multiset.induction with
  | empty => simp [LprodP_zero]
  | cons a t ih =>
    have ha : a ≠ 0 := h a (Multiset.mem_cons_self a t)
    have ht : ∀ b ∈ t, b ≠ 0 := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    rw [LprodP_cons, Multiset.card_cons,
      Polynomial.natDegree_mul (ne_zero_one_sub_C_mul_X ha) (ne_zero_LprodP ht),
      natDegree_one_sub_C_mul_X ha, ih ht]
    omega

/-- `∏_{α ∈ s}(1 − α X)` 的首项系数是 `∏(−α)`（`α ≠ 0`）。 -/
theorem leadingCoeff_LprodP {s : Multiset ℂ} (h : ∀ a ∈ s, a ≠ 0) :
    (LprodP s).leadingCoeff = (s.map fun a => -a).prod := by
  induction s using Multiset.induction with
  | empty => simp [LprodP_zero]
  | cons a t ih =>
    have ha : a ≠ 0 := h a (Multiset.mem_cons_self a t)
    have ht : ∀ b ∈ t, b ≠ 0 := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    rw [LprodP_cons, Multiset.map_cons, Multiset.prod_cons, Polynomial.leadingCoeff_mul,
      leadingCoeff_one_sub_C_mul_X ha, ih ht]

/-- 首项系数（幂级数形式）。 -/
theorem coeff_top_Lprod {s : Multiset ℂ} (h : ∀ a ∈ s, a ≠ 0) :
    PowerSeries.coeff s.card (Lprod s) = (s.map fun a => -a).prod := by
  rw [← coe_LprodP s, Polynomial.coeff_coe]
  have h1 : (LprodP s).coeff s.card = (LprodP s).leadingCoeff := by
    rw [Polynomial.leadingCoeff, natDegree_LprodP h]
  rw [h1, leadingCoeff_LprodP h]

/-- 常数项：`∏(1 − α u)` 在 `u = 0` 处取值 `1`。 -/
theorem coeff_zero_Lprod (s : Multiset ℂ) : PowerSeries.coeff 0 (Lprod s) = 1 := by
  rw [← coe_LprodP s, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  induction s using Multiset.induction with
  | empty => rw [LprodP_zero]; simp
  | cons a t ih =>
    rw [LprodP_cons, Polynomial.eval_mul, ih, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

/-! ## 幂和的指标平移 -/

/-- `Pser` 在把每个 `α` 换成 `α^N` 后的系数：`p_j = Σ_α α^{Nj}`。 -/
theorem coeff_Pser_map_pow (s : Multiset ℂ) (N j : ℕ) :
    PowerSeries.coeff j (Pser (s.map fun a => a ^ N))
      = (s.map fun a => a ^ (N * j)).sum := by
  rw [coeff_Pser, Multiset.map_map]
  refine congrArg Multiset.sum ?_
  rw [Multiset.map_congr rfl]
  intro a _
  simp only [Function.comp_apply, ← pow_mul]

end FormalDerivativeRiemann
