import FormalDerivativeRiemann.StepanovSystem
import Mathlib.Data.Nat.Choose.Dvd

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# Stepanov 计数层：非零性、重数与根数界

设 `q = #F` 为奇数，`h = q / 2`，`g = f^h - 1`，`f` 为三次多项式，
`U, V ∈ blockSpace q N b`（`b ≤ (q-5)/2`）。本文件证明：

* `gU_add_V_ne_zero`：若 `(U,V) ≠ 0`，则 `gU + V ≠ 0`。
  证明用最高次项：`deg(gU) = 3h + deg U` 的剩余类落在
  `[(q-3)/2, q-4]`，而 `V` 的非零系数剩余类 `≤ b ≤ (q-5)/2`，两者不相交；
* `root_count_bound_of_solution`：非零解给出的辅助多项式 `r = f^m(gU+V)`
  在 `g` 的所有根处消失到 `m` 阶，于是 `m · #roots(g) ≤ deg r`；
* `degree_r_le`：`deg r ≤ 3m + 3h + qN + b`。

这些是把线性系统存在性转成实际根数上界的最后两步。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## 三次 `f` 与 `g = f^h - 1` 的次数 -/

/-- `f` 非零且三次时，`(f^h).natDegree = 3h`。 -/
theorem natDegree_f_pow {h : ℕ} {f : F[X]} (hf : f ≠ 0) (hfdeg : f.natDegree = 3) :
    (f ^ h).natDegree = 3 * h := by
  have hne : Polynomial.leadingCoeff f ^ h ≠ 0 :=
    pow_ne_zero h (Polynomial.leadingCoeff_ne_zero.mpr hf)
  rw [Polynomial.natDegree_pow']
  · rw [hfdeg]
    ring
  · exact hne

/-- `h ≥ 1` 时 `(f^h - 1).natDegree = 3h`。 -/
theorem natDegree_g {h : ℕ} (hh : 0 < h) {f : F[X]} (hf : f ≠ 0)
    (hfdeg : f.natDegree = 3) :
    (f ^ h - 1).natDegree = 3 * h := by
  have hpow := natDegree_f_pow (F := F) (h := h) hf hfdeg
  have hlt : (1 : F[X]).natDegree < (f ^ h).natDegree := by
    rw [hpow, Polynomial.natDegree_one]
    omega
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hpow]

/-- `3h = q + (h - 1)`（`q = 2h + 1` 为奇数）。 -/
theorem three_mul_h_eq {q h : ℕ} (hq : q = 2 * h + 1) (hh : 0 < h) :
    3 * h = q + (h - 1) := by
  omega

/-- 关键剩余类计算：`(3h + r) % q = (h - 1) + r`（当 `r ≤ h - 2`）。 -/
theorem mod_three_h_add {q h r : ℕ} (hq : q = 2 * h + 1) (hh : 0 < h)
    (hr : r ≤ h - 2) :
    (3 * h + r) % q = (h - 1) + r := by
  have hX : (h - 1) + r < q := by omega
  have h3 : 3 * h + r = ((h - 1) + r) + q * 1 := by omega
  rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hX]

/-! ## 非零性：`gU + V ≠ 0` -/

/-- **非零性**：`(U,V) ≠ 0` 且 `b ≤ (q-5)/2` 时 `gU + V ≠ 0`。

证明：若 `U ≠ 0`，`deg(gU) = 3h + deg U` 的剩余类为 `(h-1) + (deg U % q)`，
落在 `[(q-3)/2, q-4]`；`V` 的非零系数剩余类都 `≤ b ≤ (q-5)/2`，故 `V` 在
`deg(gU)` 处系数为零，`gU + V` 的最高次系数非零。 -/
theorem gU_add_V_ne_zero {N b h : ℕ} (hq : Fintype.card F = 2 * h + 1) (hh2 : 2 ≤ h)
    (hb : b ≤ h - 2) {f U V : F[X]} (hf : f ≠ 0)
    (hfdeg : f.natDegree = 3)
    (hU : U ∈ blockSpace (F := F) (Fintype.card F) N b)
    (hV : V ∈ blockSpace (F := F) (Fintype.card F) N b)
    (hne : (U, V) ≠ 0) :
    (f ^ h - 1) * U + V ≠ 0 := by
  have hh : 0 < h := by omega
  by_cases hU0 : U = 0
  · have hV0 : V ≠ 0 := by
      intro hV0
      apply hne
      rw [hU0, hV0]
      simp
    rw [hU0, mul_zero, zero_add]
    exact hV0
  · -- U ≠ 0
    have hg : f ^ h - 1 ≠ 0 := by
      have := natDegree_g (F := F) hh hf hfdeg
      intro h0
      rw [h0, Polynomial.natDegree_zero] at this
      omega
    have hdeg : ((f ^ h - 1) * U).natDegree = 3 * h + U.natDegree := by
      rw [Polynomial.natDegree_mul hg hU0, natDegree_g (F := F) hh hf hfdeg]
    -- 最高次系数非零
    have hlc : ((f ^ h - 1) * U).coeff (3 * h + U.natDegree) ≠ 0 := by
      rw [← hdeg, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg)
        (Polynomial.leadingCoeff_ne_zero.mpr hU0)
    -- V 在该次数处系数为零
    have hVcoeff : V.coeff (3 * h + U.natDegree) = 0 := by
      by_contra hc
      have hres := blockSpace_coeff_mod (F := F) hV hc
      have hUb : U.natDegree % Fintype.card F ≤ b :=
        blockSpace_coeff_mod (F := F) hU (Polynomial.leadingCoeff_ne_zero.mpr hU0)
      have hmod := mod_three_h_add (q := Fintype.card F) (h := h)
        (r := U.natDegree % Fintype.card F) hq hh (by omega)
      have hsplit : U.natDegree = Fintype.card F * (U.natDegree / Fintype.card F)
          + U.natDegree % Fintype.card F := (Nat.div_add_mod _ _).symm
      have hmain : (3 * h + U.natDegree) % Fintype.card F
          = (h - 1) + U.natDegree % Fintype.card F := by
        conv_lhs => rw [hsplit]
        rw [show 3 * h + (Fintype.card F * (U.natDegree / Fintype.card F)
            + U.natDegree % Fintype.card F)
            = Fintype.card F * (U.natDegree / Fintype.card F)
              + (3 * h + U.natDegree % Fintype.card F) by ring]
        rw [Nat.mul_add_mod_self_left]
        exact hmod
      rw [hmain] at hres
      clear hsplit
      have hcontr : h - 1 ≤ h - 2 :=
        le_trans (Nat.le_add_right _ _) (le_trans hres hb)
      omega
    intro hzero
    have hcoeff : ((f ^ h - 1) * U + V).coeff (3 * h + U.natDegree)
        = ((f ^ h - 1) * U).coeff (3 * h + U.natDegree)
          + V.coeff (3 * h + U.natDegree) := Polynomial.coeff_add _ _ _
    rw [hzero, Polynomial.coeff_zero] at hcoeff
    rw [hVcoeff, add_zero] at hcoeff
    exact hlc hcoeff.symm

/-! ## 辅助多项式的次数预算 -/

/-- `r = f^m (gU + V)` 的次数上界 `3m + 3h + qN + b`。 -/
theorem degree_r_le {N b m h : ℕ} (hh : 0 < h) {f U V : F[X]} (hf : f ≠ 0)
    (hfdeg : f.natDegree = 3)
    (hU : U ∈ blockSpace (F := F) (Fintype.card F) N b)
    (hV : V ∈ blockSpace (F := F) (Fintype.card F) N b) :
    (f ^ m * ((f ^ h - 1) * U + V)).natDegree
      ≤ 3 * m + (3 * h + (Fintype.card F * N + b)) := by
  have hgdeg : (f ^ h - 1).natDegree ≤ 3 * h := by
    rw [natDegree_g (F := F) hh hf hfdeg]
  have hUdeg : U.natDegree ≤ Fintype.card F * N + b := by
    have := blockSpace_natDegree_le (F := F) (q := Fintype.card F) (N := N) (b := b) hU
    omega
  have hVdeg : V.natDegree ≤ Fintype.card F * N + b := by
    have := blockSpace_natDegree_le (F := F) (q := Fintype.card F) (N := N) (b := b) hV
    omega
  have hfm : (f ^ m).natDegree ≤ 3 * m := by
    rw [natDegree_f_pow (F := F) hf hfdeg]
  calc (f ^ m * ((f ^ h - 1) * U + V)).natDegree
      ≤ (f ^ m).natDegree + ((f ^ h - 1) * U + V).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 3 * m + max ((f ^ h - 1) * U).natDegree V.natDegree := by
        have h1 : ((f ^ h - 1) * U + V).natDegree
            ≤ max ((f ^ h - 1) * U).natDegree V.natDegree :=
          Polynomial.natDegree_add_le _ _
        have h2 : ((f ^ h - 1) * U).natDegree
            ≤ (f ^ h - 1).natDegree + U.natDegree := Polynomial.natDegree_mul_le
        omega
    _ ≤ 3 * m + (3 * h + (Fintype.card F * N + b)) := by
        have h3 : ((f ^ h - 1) * U).natDegree ≤ 3 * h + (Fintype.card F * N + b) := by
          have := Polynomial.natDegree_mul_le (p := f ^ h - 1) (q := U)
          omega
        omega

/-! ## 从非零解到根数上界 -/

/-- 阶乘在特征 `p` 中的非零性：`j < ringChar F ⇒ (j! : F) ≠ 0`。 -/
theorem factorial_cast_ne_zero {j : ℕ} (hj : j < ringChar F) :
    ((Nat.factorial j : ℕ) : F) ≠ 0 := by
  intro h0
  have hdvd : ringChar F ∣ Nat.factorial j :=
    (CharP.cast_eq_zero_iff F (ringChar F) (Nat.factorial j)).mp h0
  have hprime : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
  have hle := hprime.dvd_factorial.mp hdvd
  omega

/-- **根数上界**：线性系统的非零解给出
`m · #roots(f^h - 1) ≤ 3m + 3h + qN + b`。 -/
theorem root_count_bound_of_solution {N b m h : ℕ}
    (hq : Fintype.card F = 2 * h + 1) (hh2 : 2 ≤ h)
    (hm : m ≤ ringChar F) (hb1 : 1 ≤ b) (hb : b ≤ h - 2)
    (hbq : b + 2 * m + 2 < Fintype.card F) (hq1 : 1 < Fintype.card F)
    (hNb : N + b + 2 * m < Fintype.card F)
    {f : F[X]} (hf : f ≠ 0) (hfdeg : f.natDegree = 3)
    (hM : (X ^ Fintype.card F - X : F[X]).Monic)
    (hDim : ∑ j : Fin m, (N + b + 2 * (j : ℕ) + 1) < 2 * ((N + 1) * (b + 1))) :
    m * rootCount F (f ^ h - 1)
      ≤ 3 * m + (3 * h + (Fintype.card F * N + b)) := by
  have hh : 0 < h := by omega
  obtain ⟨x, hxne, hx0⟩ :=
    exists_vanish_solution (F := F) (h := h) hh hb1 hbq hq1 hNb hfdeg hM hDim
  -- 取 U, V 与 r
  set U : F[X] := (x.1 : F[X]) with hUdef
  set V : F[X] := (x.2 : F[X]) with hVdef
  have hU : U ∈ blockSpace (F := F) (Fintype.card F) N b := by
    rw [hUdef]
    exact x.1.2
  have hV : V ∈ blockSpace (F := F) (Fintype.card F) N b := by
    rw [hVdef]
    exact x.2.2
  have hne : (U, V) ≠ 0 := by
    rw [hUdef, hVdef]
    intro h0
    apply hxne
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst h0)
    · exact Subtype.ext (congrArg Prod.snd h0)
  set g : F[X] := f ^ h - 1 with hgdef
  set r : F[X] := f ^ m * (g * U + V) with hrdef
  have hgU : g * U + V ≠ 0 :=
    gU_add_V_ne_zero (F := F) (N := N) (b := b) (h := h) hq hh2 hb hf hfdeg hU hV hne
  have hr : r ≠ 0 := by
    rw [hrdef]
    exact mul_ne_zero (pow_ne_zero m hf) hgU
  -- 在所有 g 的根处 Hasse 系数消失
  have hhasse : ∀ y : F, g.eval y = 0 → ∀ j < m, (hasseDeriv j r).eval y = 0 := by
    intro y hy j hj
    have hy' : (f ^ h - 1).eval y = 0 := by
      rw [← hgdef]
      exact hy
    -- V_j 在 y 处为零
    have hVjy : (stepIter h m f j (U, V)).2.eval y = 0 := by
      have hmod := vanish_condition_of_solution (F := F) hh hb1 hbq hq1 hNb hfdeg hM x hx0 ⟨j, hj⟩
      have hdvd : (X ^ Fintype.card F - X : F[X]) ∣ (stepIter h m f j (U, V)).2 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hM).mp hmod
      rcases hdvd with ⟨W, hW⟩
      rw [hW, Polynomial.eval_mul]
      have hyq : y ^ Fintype.card F = y := FiniteField.pow_card y
      have hzero : (X ^ Fintype.card F - X : F[X]).eval y = 0 := by
        simp [hyq]
      rw [hzero, zero_mul]
    -- 普通导数在 y 处为零
    have heval : (derivative^[j] r).eval y = 0 := by
      have hmain := iterate_derivative_main h m hh (f := f) U V j (le_of_lt hj)
      rw [hrdef, hgdef, hmain]
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, hy', hVjy]
    -- Hasse 与普通导数的桥
    have hfact := congrArg (fun p : F[X] => p.eval y)
      (congrFun (Polynomial.factorial_smul_hasseDeriv (R := F) j) r)
    have h1 : ((Nat.factorial j : ℕ) : F) * (hasseDeriv j r).eval y
        = (derivative^[j] r).eval y := by
      simpa [Polynomial.smul_eq_C_mul, Polynomial.eval_mul] using hfact
    rw [heval] at h1
    have hjfact : ((Nat.factorial j : ℕ) : F) ≠ 0 :=
      factorial_cast_ne_zero (lt_of_lt_of_le hj hm)
    exact (mul_eq_zero.mp h1).resolve_left hjfact
  -- 计数
  have hcount := mul_rootCount_le_natDegree_of_hasse (F := F) (p := r) (g := g) (m := m) hr hhasse
  rw [hgdef] at hcount
  have hdeg := degree_r_le (F := F) (N := N) (b := b) (m := m) (h := h) hh hf hfdeg hU hV
  exact le_trans hcount hdeg

end FormalDerivativeRiemann
