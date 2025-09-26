import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp

import FormalDerivativeSchanuel.Positive.Carlitz

/-!
# Carlitz 指数函数方程（25 号 · 第 2 步·核心）

`exp_C(θz) = θ·exp_C(z) + exp_C(z)²`，即 Carlitz 模相容性 `exp_C ∘ θ = C_θ ∘ exp_C`
在系数层的展开。

结构：
1. 数论引理：`2^i + 2^j = 2^{m+1} ↔ i = j = m`；
2. `exp_C²` 系数：幂次位置为 `D_m⁻¹²`，其余为零（非对角项经 swap 配对在特征 2 下抵消）；
3. 函数方程：逐系数比较，递归式 `D_{n+1} = (θ^{2^{n+1}} − θ) · D_n²` 完成匹配。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Carlitz

/-! ## 2 的幂数论 -/

/-- `2^i + 2^j = 2^{m+1}` 当且仅当 `i = j = m`。 -/
theorem two_pow_add_two_pow_iff {i j m : ℕ} :
    2 ^ i + 2 ^ j = 2 ^ (m + 1) ↔ i = m ∧ j = m := by
  constructor
  · intro h
    induction m generalizing i j with
    | zero =>
        rcases i with _|i'
        · rcases j with _|j'
          · exact ⟨rfl, rfl⟩
          · have hge : 2 ≤ 2 ^ (j' + 1) := Nat.one_lt_pow (by omega) (by norm_num)
            omega
        · rcases j with _|j'
          · have hge : 2 ≤ 2 ^ (i' + 1) := Nat.one_lt_pow (by omega) (by norm_num)
            omega
          · have hge : 2 ≤ 2 ^ (i' + 1) := Nat.one_lt_pow (by omega) (by norm_num)
            have hge2 : 1 ≤ 2 ^ (j' + 1) := Nat.one_le_pow _ _ (by norm_num)
            omega
    | succ m ih =>
        rcases i with _|i'
        · rcases j with _|j'
          · -- 1 + 1 = 2^{m+2}
            norm_num at h
            rw [show (2 : ℕ) = 2 ^ 1 by rfl] at h
            have := Nat.pow_right_injective (by norm_num : 1 < 2) h
            omega
          · -- i = 0, j ≥ 1：左奇右偶
            have h1 : (2 ^ 0 + 2 ^ (j' + 1)) % 2 = 1 := by
              have : 2 ^ (j' + 1) % 2 = 0 := by
                rw [pow_succ]
                simp [Nat.mul_mod]
              omega
            have h2 : 2 ^ (m + 1 + 1) % 2 = 0 := by
              have : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by
                rw [show m + 1 + 1 = m + 2 by omega,
                  show 2 ^ (m + 2) = 2 ^ (m + 1 + 1) by omega, pow_succ, mul_comm]
              rw [this]
              simp [Nat.mul_mod]
            have hmod := congrArg (fun x => x % 2) h
            rw [h1, h2] at hmod
            omega
        · rcases j with _|j'
          · -- i ≥ 1, j = 0：对称
            have h1 : (2 ^ (i' + 1) + 2 ^ 0) % 2 = 1 := by
              have : 2 ^ (i' + 1) % 2 = 0 := by
                rw [pow_succ]
                simp [Nat.mul_mod]
              omega
            have h2 : 2 ^ (m + 1 + 1) % 2 = 0 := by
              have : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by
                rw [show m + 1 + 1 = m + 2 by omega,
                  show 2 ^ (m + 2) = 2 ^ (m + 1 + 1) by omega, pow_succ, mul_comm]
              rw [this]
              simp [Nat.mul_mod]
            have hmod := congrArg (fun x => x % 2) h
            rw [h1, h2] at hmod
            omega
          · -- i, j ≥ 1：除以 2 后用归纳假设
            rw [pow_succ, pow_succ] at h
            have hrhs : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by
              rw [pow_succ, mul_comm]
            rw [hrhs] at h
            rw [← add_mul, mul_comm _ (2 : ℕ)] at h
            replace h := Nat.eq_of_mul_eq_mul_left (show (0 : ℕ) < 2 by norm_num) h
            obtain ⟨hi, hj⟩ := ih h
            exact ⟨by omega, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rw [← two_mul, mul_comm, ← Nat.pow_succ]

/-! ## exp_C 平方的系数 -/

variable {K : Type*} [Field K] [CharP K 2]

/-- `exp_C²` 在 `2^{m+1}` 处的系数为 `D_m⁻¹²`（对角贡献）。 -/
theorem coeff_expCarlitz_sq_pow (θ : K) (m : ℕ) :
    PowerSeries.coeff (2 ^ (m + 1)) (expCarlitz θ * expCarlitz θ) =
      (carlitzD θ m)⁻¹ ^ 2 := by
  classical
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (⟨2 ^ m, 2 ^ m⟩ : ℕ × ℕ)]
  · show PowerSeries.coeff (2 ^ m) (expCarlitz θ) *
      PowerSeries.coeff (2 ^ m) (expCarlitz θ) = (carlitzD θ m)⁻¹ ^ 2
    rw [coeff_expCarlitz_pow, ← pow_two]
  · intro b hb hneq
    have hsum := Finset.mem_antidiagonal.mp hb
    by_cases h1 : ∃ i, b.1 = 2 ^ i
    · obtain ⟨i, hb1⟩ := h1
      by_cases h2 : ∃ j, b.2 = 2 ^ j
      · obtain ⟨j, hb2⟩ := h2
        have heq : 2 ^ i + 2 ^ j = 2 ^ (m + 1) := by rw [← hb1, ← hb2, hsum]
        obtain ⟨hmi, hmj⟩ := two_pow_add_two_pow_iff.mp heq
        exact (hneq (Prod.ext
          (show b.1 = (2 ^ m, 2 ^ m).1 from hb1.trans (by rw [hmi]))
          (show b.2 = (2 ^ m, 2 ^ m).2 from hb2.trans (by rw [hmj])))).elim
      · rw [coeff_expCarlitz_not_pow θ _ (fun j hj => h2 ⟨j, hj⟩)]
        simp
    · rw [coeff_expCarlitz_not_pow θ _ (fun i hi => h1 ⟨i, hi⟩)]
      simp
  · intro h
    exact absurd (by
      rw [Finset.mem_antidiagonal]
      show (2 : ℕ) ^ m + 2 ^ m = 2 ^ (m + 1)
      rw [Nat.pow_succ, ← two_mul, mul_comm]) h

/-- `exp_C²` 在非 `2^{m+1}` 处的系数为零。 -/
theorem coeff_expCarlitz_sq_ne (θ : K) (n : ℕ) (hn : ∀ m, n ≠ 2 ^ (m + 1)) :
    PowerSeries.coeff n (expCarlitz θ * expCarlitz θ) = 0 := by
  classical
  rw [PowerSeries.coeff_mul]
  set c := fun m : ℕ => PowerSeries.coeff m (expCarlitz θ) with hc
  set t := fun x : ℕ × ℕ => c x.1 * c x.2 with ht
  have htsymm : ∀ x : ℕ × ℕ, t x.swap = t x := by
    intro x
    cases x with | mk a b =>
      show c b * c a = c a * c b
      rw [mul_comm]
  have hdiag : ∀ x ∈ Finset.antidiagonal n, x.1 = x.2 → t x = 0 := by
    intro x hx hxx
    have hsum := Finset.mem_antidiagonal.mp hx
    unfold t c
    by_cases hp : ∃ i, x.1 = 2 ^ i
    · obtain ⟨i, hx1⟩ := hp
      -- n = 2·2^i = 2^{i+1} 与 hn 矛盾
      have h2 : n = 2 ^ (i + 1) := by
        rw [← hsum, ← hxx, hx1, ← two_mul, mul_comm, ← Nat.pow_succ]
      exact absurd h2 (hn i)
    · rw [coeff_expCarlitz_not_pow θ _ (fun i hi => hp ⟨i, hi⟩)]
      simp
  -- 三歧分拆：S = Σ_{lt} + Σ_{gt} + Σ_{eq}；gt 与 lt 经 swap 双射且 t 对称；eq 项为零
  have hswap_eq : ∑ x ∈ (Finset.antidiagonal n).filter (fun x => x.2 < x.1), t x =
      ∑ x ∈ (Finset.antidiagonal n).filter (fun x => x.1 < x.2), t x := by
    refine Finset.sum_bij' (fun x _ => (x.2, x.1)) (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨had, hgt⟩ := Finset.mem_filter.mp hx
      have hsum := Finset.mem_antidiagonal.mp had
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_antidiagonal.mpr (by omega), hgt⟩
    · intro x hx
      obtain ⟨had, hlt⟩ := Finset.mem_filter.mp hx
      have hsum := Finset.mem_antidiagonal.mp had
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_antidiagonal.mpr (by omega), hlt⟩
    · intro x hx
      exact Prod.eta _
    · intro x hx
      exact Prod.eta _
    · intro x hx
      unfold t c
      exact mul_comm _ _
  have hdecomp : ∑ x ∈ Finset.antidiagonal n, t x =
      ∑ x ∈ (Finset.antidiagonal n).filter (fun x => x.1 < x.2), t x +
      ∑ x ∈ (Finset.antidiagonal n).filter (fun x => x.2 < x.1), t x +
      ∑ x ∈ (Finset.antidiagonal n).filter (fun x => x.1 = x.2), t x := by
    classical
    have h1 : ∀ x ∈ Finset.antidiagonal n,
        t x = (if x.1 < x.2 then t x else 0) +
          (if x.2 < x.1 then t x else 0) + (if x.1 = x.2 then t x else 0) := by
      intro x hx
      rcases Nat.lt_trichotomy x.1 x.2 with hlt | heq | hgt
      · rw [if_pos hlt, if_neg (by omega : ¬(x.2 < x.1)), if_neg (by omega : ¬(x.1 = x.2)),
          add_zero, add_zero]
      · rw [if_neg (by omega : ¬(x.1 < x.2)), if_neg (by omega : ¬(x.2 < x.1)), if_pos heq,
          zero_add, zero_add]
      · rw [if_neg (by omega : ¬(x.1 < x.2)), if_pos hgt, if_neg (by omega : ¬(x.1 = x.2)),
          zero_add, add_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
  have heq_zero : ∑ x ∈ (Finset.antidiagonal n).filter (fun x => x.1 = x.2), t x = 0 :=
    Finset.sum_eq_zero fun x hx =>
      hdiag x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  rw [hdecomp, hswap_eq, heq_zero, add_zero, ← two_mul]
  rw [show (2 : K) = 0 from CharP.cast_eq_zero K 2, zero_mul]

/-! ## 函数方程 -/

/-- `exp_C(θz)` 的系数刻画：`θ^n · [n 次系数 of exp_C]`。 -/
noncomputable def expCarlitzTheta (θ : K) : PowerSeries K :=
  PowerSeries.mk fun n => θ ^ n * PowerSeries.coeff n (expCarlitz θ)

/-- **Carlitz 模相容性**：`exp_C(θz) = θ·exp_C(z) + exp_C(z)²`。
即 `exp_C ∘ C_θ = C_θ ∘ exp_C` 在生成元 `θ` 处的系数内容。 -/
theorem expCarlitz_theta (θ : K) (hD : ∀ m, 1 ≤ m → θ ^ 2 ^ m ≠ θ) :
    expCarlitzTheta θ = PowerSeries.C θ * expCarlitz θ + expCarlitz θ * expCarlitz θ := by
  classical
  ext n
  rw [expCarlitzTheta, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul]
  rcases n with _|n
  · -- n = 0：两侧皆 0
    have hc : PowerSeries.coeff 0 (expCarlitz θ) = 0 :=
      coeff_expCarlitz_not_pow θ 0 (fun i hi => by
        have : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
        omega)
    rw [hc, mul_zero, mul_zero, PowerSeries.coeff_mul]
    simp [hc]
  · -- n + 1：按是否为 2 的幂分情形
    by_cases h : ∃ i, n + 1 = 2 ^ i
    · obtain ⟨i, hi⟩ := h
      rw [hi]
      rcases i with _|i
      · -- n+1 = 1 = 2^0：一次项
        have hsq : PowerSeries.coeff 1 (expCarlitz θ * expCarlitz θ) = 0 :=
          coeff_expCarlitz_sq_ne θ 1 (fun m hm => by
            have hge : 2 ≤ 2 ^ (m + 1) := Nat.one_lt_pow (by omega) (by norm_num)
            omega)
        rw [coeff_expCarlitz_pow θ 0, carlitzD_zero, inv_one,
          show PowerSeries.coeff (2 ^ 0) (expCarlitz θ * expCarlitz θ) = 0 from hsq]
        norm_num
      · -- n+1 = 2^{i+1}：递归式匹配
        have h1 : carlitzD θ (i + 1) ≠ 0 := carlitzD_ne_zero θ hD (i + 1)
        have h2 : carlitzD θ i ≠ 0 := carlitzD_ne_zero θ hD i
        have h3 : θ ^ 2 ^ (i + 1) - θ ≠ 0 := sub_ne_zero.mpr (hD (i + 1) (by omega))
        rw [coeff_expCarlitz_pow θ (i + 1), coeff_expCarlitz_sq_pow θ i, carlitzD_succ]
        field_simp
        ring
    · -- 非 2 的幂：两侧皆 0
      rw [coeff_expCarlitz_not_pow θ _ (fun i hi => h ⟨i, hi⟩), mul_zero,
        coeff_expCarlitz_sq_ne θ _ (fun m hm => h ⟨m + 1, hm⟩)]
      simp

end Carlitz
end Positive
end FormalDerivativeSchanuel
