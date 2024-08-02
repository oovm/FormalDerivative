import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Finite.Basic

/-!
# 整除事件的相关性结构：独立、互斥与同余相容

在 `F[X]` 上对首一 `P, Q` 取重数读数 `v_P, v_Q`，设 `d = deg P`、`e = deg Q`。
本模块形式化决定相关性的三件结构，全部精确、无渐近：

1. **互素联合 = 乘积整除**：`P ∣ p ∧ Q ∣ p ↔ P·Q ∣ p`。
   样本大小立刻给出互斥：`P·Q ∣ p` 且 `p ≠ 0` 时 `d + e ≤ natDegree p`，
   故在次数预算 `n < d + e` 的窗口里两个事件不可能同时发生；
2. **固定和 `P = Q` 的相容性**：`P ∣ F` 与 `P ∣ A − F` 共存当且仅当 `P ∣ A`；
3. **固定和 `P ≠ Q` 的 CRT 特解**：`P, Q` 互素时，存在 `r` 使
   `P ∣ r` 且 `Q ∣ A − r`，从而解集非空且是 `P·Q` 陪集
   （`F ↦ F − r` 给出解集与 `{F : P·Q ∣ F}` 的双射）。

**未形式化的下一步**：精确计数 `q^{n-d-e}`。它需要 `MonicPoly F n` 的
`Fintype` 结构与次数引理；本包当前快照的 `divByMonic`/`degree` API 冲突
过多，强行堆砌会掩盖数学内容，故如实留为接口，不写半吊子证明。
-/

namespace FormalDerivativeParity

open Polynomial

variable {F : Type*} [Field F]

/-- 互素：联合整除当且仅当乘积整除。 -/
theorem and_dvd_mul {P Q p : F[X]} (hcop : IsCoprime P Q) :
    (P ∣ p ∧ Q ∣ p) ↔ P * Q ∣ p := by
  constructor
  · rintro ⟨hp, hq⟩
    exact IsCoprime.mul_dvd hcop hp hq
  · rintro hcd
    exact ⟨(dvd_mul_right P Q).trans hcd, (dvd_mul_left Q P).trans hcd⟩

/-- **互斥机制**：`P·Q ∣ p` 且 `p ≠ 0` 时 `deg P + deg Q ≤ natDegree p`。
次数预算 `n < d + e` 的窗口里，`P ∣ p` 与 `Q ∣ p` 不可能同时成立。 -/
theorem degree_sum_le_of_dvd_mul {P Q p : F[X]} (hPQ : P * Q ∣ p)
    (hp : p ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    P.natDegree + Q.natDegree ≤ p.natDegree := by
  obtain ⟨h, rfl⟩ := hPQ
  have hne : h ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hp
    exact hp rfl
  rw [natDegree_mul (mul_ne_zero hP hQ) hne, natDegree_mul hP hQ]
  exact Nat.le_add_right _ _

/-- 窗口版本：`n < d + e` 时，首一 `n` 次多项式中 `P ∣ p ∧ Q ∣ p` 无解。 -/
theorem no_common_multiple {P Q : F[X]} {d e n : ℕ}
    (hP : P.Monic) (hQ : Q.Monic) (hcop : IsCoprime P Q)
    (hd : P.natDegree = d) (he : Q.natDegree = e)
    (hlt : n < d + e) {p : F[X]} (hp : p.Monic) (hpn : p.natDegree = n) :
    ¬ (P ∣ p ∧ Q ∣ p) := by
  rintro h
  have hPQ : P * Q ∣ p := (and_dvd_mul hcop).mp h
  have h1 : P.natDegree + Q.natDegree ≤ p.natDegree :=
    degree_sum_le_of_dvd_mul hPQ hp.ne_zero hP.ne_zero hQ.ne_zero
  rw [hd, he, hpn] at h1
  omega

/-- **固定和 `P = Q` 的相容性**：`P ∣ F` 与 `P ∣ A − F` 共存当且仅当 `P ∣ A`。
相容时两条件由一个条件决定；不相容时解集为空。 -/
theorem fixed_sum_compat_iff {P A F : F[X]} :
    P ∣ F → (P ∣ A - F ↔ P ∣ A) := by
  intro hF
  constructor
  · intro h
    have : P ∣ F + (A - F) := hF.add h
    convert this using 1
    ring
  · intro hA
    exact hA.sub hF

/-- **固定和 `P ≠ Q` 的 CRT 特解**：`P, Q` 互素时，存在 `r` 同时满足
`P ∣ r` 与 `Q ∣ A − r`。由此解集非空，且 `F ↦ F − r` 把解集双射到
`{F : P·Q ∣ F}`。 -/
theorem crt_particular_solution {P Q A : F[X]} (hcop : IsCoprime P Q) :
    ∃ r : F[X], P ∣ r ∧ Q ∣ A - r := by
  obtain ⟨u, v, hbez⟩ : ∃ u v : F[X], u * P + v * Q = 1 := hcop
  refine ⟨A * u * P, ⟨A * u, by ring⟩, ?_⟩
  have : (1 : F[X]) - u * P = v * Q := by
    have : u * P + v * Q = 1 := hbez
    rw [← this]
    ring
  have : A - A * u * P = A * (v * Q) := by
    have : A - A * u * P = A * (1 - u * P) := by ring
    rw [this, ‹(1 : F[X]) - u * P = v * Q›]
  rw [this]
  exact ⟨A * v, by ring⟩

/-- **解集的陪集结构**：给定特解 `r`（`P ∣ r`、`Q ∣ A − r`）且 `P, Q` 互素，
`P ∣ F ∧ Q ∣ A − F` 当且仅当 `P·Q ∣ F − r`。
解集恰是 `r + (P·Q)` 的陪集——样本大小（次数预算）决定它非空与否。 -/
theorem fixed_sum_coset {P Q A r F : F[X]} (hcop : IsCoprime P Q)
    (hrP : P ∣ r) (hrQ : Q ∣ A - r) :
    (P ∣ F ∧ Q ∣ A - F) ↔ P * Q ∣ F - r := by
  constructor
  · rintro ⟨hF, hAF⟩
    have h1 : P ∣ F - r := hF.sub hrP
    have h2 : Q ∣ F - r := by
      have : F - r = (A - r) - (A - F) := by ring
      rw [this]
      exact hrQ.sub hAF
    exact IsCoprime.mul_dvd hcop h1 h2
  · rintro h
    refine ⟨?_, ?_⟩
    · have : F = (F - r) + r := by ring
      rw [this]
      exact ((dvd_mul_right P Q).trans h).add hrP
    · have : A - F = (A - r) - (F - r) := by ring
      rw [this]
      exact hrQ.sub ((dvd_mul_left Q P).trans h)

end FormalDerivativeParity
