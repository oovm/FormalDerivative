import FormalDerivativeRiemann.ArtinSchreierFiber
import Mathlib.Analysis.Real.Sqrt

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

/-!
# 特征二 Artin–Schreier 曲线的 Gauss 和平方根界（逻辑块 F1-c）

对 `C_h : y² + y = x^{2^h+1}`（`F₂` 上），第 `n` 层的点数误差是迹二次型的指数和

  `S_n = Σ_{x ∈ F_{2^n}} (-1)^{Tr(x^{2^h+1})}`。

本文件证明 `|S_n| ≤ 2^h · 2^{n/2} = 2g·√q`（`g = 2^{h-1}`），不使用曲线 RH：

* `Qh_add`：`Q(x+u) = Q(x) + Q(u) + B(x,u)`，`B(x,u) = Tr(x^{2^h}u + xu^{2^h})`；
* 正交性：`|S|² = q · Σ_{v ∈ rad B} (-1)^{Q(v)}`（对 `x` 的平移求和，
  `B(·,v)` 非零则特征和为 0）；
* 根空间：`rad B ⊆ {v : v^{2^{2h}} = v}`（迹配对非退化 +
  `Tr(x^{2^h}v) = Tr(x·v^{2^{n-h}})`，需 `h < n`）；
* 根数：`X^{2^{2h}} - X` 的次数界给出 `|rad B| ≤ 2^{2h}`；
* 于是 `|S|² ≤ q·2^{2h}`，即 `|S| ≤ 2^h√q`。`h ≥ n` 时用平凡界 `|S| ≤ q ≤ 2^h`。
-/

namespace FormalDerivativeRiemann
namespace ArtinSchreier

open Polynomial Finset
open scoped BigOperators

variable {n : ℕ}

local instance instFintypeGF2 (n : ℕ) : Fintype (GaloisField 2 n) := Fintype.ofFinite _
local instance instDecEqGF2 (n : ℕ) : DecidableEq (GaloisField 2 n) := Classical.decEq _

/-- 迹二次型：`Q_h(x) = Tr(x^{2^h+1})`。 -/
def Qh (h : ℕ) (x : GaloisField 2 n) : ZMod 2 := tr2 (x ^ (2 ^ h + 1))

/-- 极化型：`B_h(x,v) = Tr(x^{2^h} v + x v^{2^h})`。 -/
def Bh (h : ℕ) (x v : GaloisField 2 n) : ZMod 2 :=
  tr2 (x ^ (2 ^ h) * v + x * v ^ (2 ^ h))

/-- 迹字符的实值：`0 ↦ 1`，`1 ↦ -1`。 -/
def epsR (t : ZMod 2) : ℝ := if t = 0 then 1 else -1

theorem epsR_zero : epsR 0 = 1 := by simp [epsR]

theorem epsR_one : epsR 1 = -1 := by
  rw [epsR]
  have h : (1 : ZMod 2) ≠ 0 := by decide
  rw [if_neg h]

theorem zmod_two_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide

theorem epsR_add (a b : ZMod 2) : epsR (a + b) = epsR a * epsR b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · simp [epsR]
  · rw [zero_add, epsR_zero, epsR_one]; ring
  · rw [add_zero, epsR_one, epsR_zero]; ring
  · rw [h11, epsR_zero, epsR_one]
    norm_num

theorem epsR_sq (t : ZMod 2) : epsR t * epsR t = 1 := by
  rcases zmod_two_cases t with rfl | rfl
  · rw [epsR_zero]; norm_num
  · rw [epsR_one]; norm_num

theorem epsR_abs (t : ZMod 2) : |epsR t| = 1 := by
  rcases zmod_two_cases t with rfl | rfl
  · rw [epsR_zero, abs_one]
  · rw [epsR_one, abs_neg, abs_one]

/-- 二次型展开：`Q(x+u) = Q(x) + Q(u) + B(x,u)`。 -/
theorem Qh_add (h : ℕ) (x u : GaloisField 2 n) :
    Qh h (x + u) = Qh h x + Qh h u + Bh h x u := by
  unfold Qh Bh
  have hexp : (x + u) ^ (2 ^ h + 1)
      = x ^ (2 ^ h + 1) + u ^ (2 ^ h + 1) + (x ^ (2 ^ h) * u + x * u ^ (2 ^ h)) := by
    rw [pow_succ', add_pow_char_pow]
    ring
  rw [hexp, tr2_add, tr2_add]

/-- 极化型对第一变量的加性。 -/
theorem Bh_add_left (h : ℕ) (x y v : GaloisField 2 n) :
    Bh h (x + y) v = Bh h x v + Bh h y v := by
  unfold Bh
  rw [add_pow_char_pow, add_mul, add_mul]
  rw [show (x ^ 2 ^ h * v + y ^ 2 ^ h * v) + (x * v ^ 2 ^ h + y * v ^ 2 ^ h)
      = (x ^ 2 ^ h * v + x * v ^ 2 ^ h) + (y ^ 2 ^ h * v + y * v ^ 2 ^ h) by ring]
  rw [tr2_add]

/-- 迹在 `2` 的幂次 Frobenius 下不变。 -/
theorem tr2_pow_two_pow (z : GaloisField 2 n) (m : ℕ) : tr2 (z ^ 2 ^ m) = tr2 z := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [pow_succ 2 k, pow_mul, tr2_sq, ih]

/-- `x^{2^n} = x`（`|F_{2^n}| = 2^n`）。 -/
theorem pow_card_two (hn : n ≠ 0) (x : GaloisField 2 n) : x ^ 2 ^ n = x := by
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card (p := 2) (n := n) hn
  rw [← hcard]
  exact FiniteField.pow_card x

/-- 迹配对非退化：`w ≠ 0` 时有 `x` 使 `Tr(w·x) ≠ 0`。 -/
theorem tr2_nondegenerate {w : GaloisField 2 n} (hw : w ≠ 0) :
    ∃ x, tr2 (w * x) ≠ 0 := by
  by_contra h
  push_neg at h
  have hsep := (traceForm_nondegenerate (ZMod 2) (GaloisField 2 n)).1
  refine hw (hsep w ?_)
  intro y
  show Algebra.trace (ZMod 2) (GaloisField 2 n) (w * y) = 0
  exact h y

/-- 根空间包含于 `{v : v^{2^{2h}} = v}`（`h < n`）。 -/
theorem radical_subset_root {h : ℕ} (hlt : h < n) (v : GaloisField 2 n)
    (hv : ∀ x, Bh h x v = 0) : v ^ 2 ^ (2 * h) = v := by
  -- 把 `B(x,v)` 写成 `Tr(x · (v^{2^{n-h}} + v^{2^h}))`
  have hBeq : ∀ x, Bh h x v = tr2 (x * (v ^ 2 ^ (n - h) + v ^ 2 ^ h)) := by
    intro x
    unfold Bh
    have h1 : tr2 (x ^ 2 ^ h * v) = tr2 (x * v ^ 2 ^ (n - h)) := by
      have hp := tr2_pow_two_pow (x ^ 2 ^ h * v) (n - h)
      rw [← hp]
      congr 1
      rw [mul_pow, ← pow_mul]
      rw [show 2 ^ h * 2 ^ (n - h) = 2 ^ n by rw [← pow_add]; congr 1; omega]
      rw [pow_card_two (by omega) x]
    rw [tr2_add, mul_add, tr2_add, h1]
  -- 非退化 ⇒ `v^{2^{n-h}} + v^{2^h} = 0`
  have hw : v ^ 2 ^ (n - h) + v ^ 2 ^ h = 0 := by
    by_contra hwne
    obtain ⟨x, hx⟩ := tr2_nondegenerate hwne
    rw [mul_comm] at hx
    refine hx ?_
    rw [← hBeq x]
    exact hv x
  -- 于是 `v^{2^{n-h}} = v^{2^h}`，应用 Frobenius 的 `h` 次幂
  have h2 : v ^ 2 ^ (n - h) = v ^ 2 ^ h := by
    have hneg : v ^ 2 ^ (n - h) = -v ^ 2 ^ h := by
      rw [eq_neg_iff_add_eq_zero]
      exact hw
    rw [hneg, CharTwo.neg_eq]
  have hexp : 2 ^ (2 * h) = 2 ^ h * 2 ^ h := by
    rw [← pow_add]; ring
  calc v ^ 2 ^ (2 * h) = v ^ (2 ^ h * 2 ^ h) := by rw [hexp]
    _ = (v ^ 2 ^ h) ^ 2 ^ h := pow_mul ..
    _ = (v ^ 2 ^ (n - h)) ^ 2 ^ h := by rw [h2]
    _ = v ^ 2 ^ n := by
        rw [← pow_mul, show 2 ^ (n - h) * 2 ^ h = 2 ^ n by rw [← pow_add]; congr 1; omega]
    _ = v := pow_card_two (by omega) v

/-- 根数上界：`{v : v^{2^{2h}} = v}` 至多有 `2^{2h}` 个元素。 -/
theorem root_card_le {h : ℕ} (hh : 1 ≤ h) :
    (Finset.univ.filter (fun v : GaloisField 2 n => v ^ 2 ^ (2 * h) = v)).card
      ≤ 2 ^ (2 * h) := by
  set P : (GaloisField 2 n)[X] := X ^ 2 ^ (2 * h) - X with hP
  have hlt : 1 < 2 ^ (2 * h) := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdeg : P.natDegree = 2 ^ (2 * h) := by
    rw [hP]; exact natDegree_X_pow_sub_X hlt
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hfeq : (Finset.univ.filter (fun v : GaloisField 2 n => v ^ 2 ^ (2 * h) = v))
      = P.roots.toFinset := by
    ext v
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hPne]
    simp only [Finset.mem_univ, true_and, Polynomial.IsRoot.def, hP, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
  calc (Finset.univ.filter (fun v : GaloisField 2 n => v ^ 2 ^ (2 * h) = v)).card
      = P.roots.toFinset.card := by rw [hfeq]
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = 2 ^ (2 * h) := hdeg

/-- 内层特征和：`v` 在极化型根空间时等于 `q`，否则等于 `0`。 -/
theorem inner_sum_eq (h : ℕ) (v : GaloisField 2 n) :
    (∑ x : GaloisField 2 n, epsR (Bh h x v))
      = if (∀ x, Bh h x v = 0) then (Fintype.card (GaloisField 2 n) : ℝ) else 0 := by
  by_cases hv : ∀ x, Bh h x v = 0
  · rw [if_pos hv]
    have hone : (∑ x : GaloisField 2 n, epsR (Bh h x v))
        = ∑ _x : GaloisField 2 n, (1 : ℝ) :=
      Finset.sum_congr rfl fun x _ => by rw [hv x, epsR_zero]
    rw [hone]
    simp
  · rw [if_neg hv]
    have hne : ∃ x, Bh h x v ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hv hc
    obtain ⟨x₀, hx₀⟩ := hne
    have hx₁ : Bh h x₀ v = 1 := by
      rcases zmod_two_cases (Bh h x₀ v) with h0 | h1
      · exact absurd h0 hx₀
      · exact h1
    have hshift : (∑ x : GaloisField 2 n, epsR (Bh h x v))
        = ∑ x : GaloisField 2 n, epsR (Bh h (x + x₀) v) := by
      rw [← Equiv.sum_comp (Equiv.addRight x₀) (fun x => epsR (Bh h x v))]
      rfl
    rw [hshift]
    have hneg : (∑ x : GaloisField 2 n, epsR (Bh h (x + x₀) v))
        = -(∑ x : GaloisField 2 n, epsR (Bh h x v)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Bh_add_left, hx₁, epsR_add, epsR_one]
      ring
    rw [hneg]
    have := hshift
    linarith

/-- **平方恒等式**：`S² = q · Σ_v (-1)^{Q(v)}·[v ∈ rad B]`（指示函数形式）。 -/
theorem sq_sum_eq (h : ℕ) :
    (∑ x : GaloisField 2 n, epsR (Qh h x)) * (∑ x : GaloisField 2 n, epsR (Qh h x))
      = (Fintype.card (GaloisField 2 n) : ℝ)
        * ∑ v : GaloisField 2 n,
            epsR (Qh h v) * (if (∀ x, Bh h x v = 0) then (1 : ℝ) else 0) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hstep1 : ∀ x : GaloisField 2 n,
      (∑ u : GaloisField 2 n, epsR (Qh h x) * epsR (Qh h u))
        = ∑ v : GaloisField 2 n, epsR (Qh h x) * epsR (Qh h (x + v)) := by
    intro x
    rw [← Equiv.sum_comp (Equiv.addLeft x) (fun u => epsR (Qh h x) * epsR (Qh h u))]
    rfl
  simp only [hstep1]
  have hstep2 : ∀ (x v : GaloisField 2 n),
      epsR (Qh h x) * epsR (Qh h (x + v)) = epsR (Qh h v) * epsR (Bh h x v) := by
    intro x v
    have hsq : epsR (Qh h x) * epsR (Qh h x) = 1 := epsR_sq _
    calc epsR (Qh h x) * epsR (Qh h (x + v))
        = epsR (Qh h x) * (epsR (Qh h x) * epsR (Qh h v) * epsR (Bh h x v)) := by
          rw [Qh_add, epsR_add, epsR_add]
      _ = epsR (Qh h v) * epsR (Bh h x v) := by
          rw [show epsR (Qh h x) * (epsR (Qh h x) * epsR (Qh h v) * epsR (Bh h x v))
              = (epsR (Qh h x) * epsR (Qh h x)) * (epsR (Qh h v) * epsR (Bh h x v)) by ring,
            hsq, one_mul]
  simp only [hstep2]
  rw [Finset.sum_comm]
  have hstep3 : ∀ v : GaloisField 2 n,
      (∑ x : GaloisField 2 n, epsR (Qh h v) * epsR (Bh h x v))
        = epsR (Qh h v) * (∑ x : GaloisField 2 n, epsR (Bh h x v)) :=
    fun v => (Finset.mul_sum ..).symm
  simp only [hstep3]
  simp only [inner_sum_eq]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : ∀ x, Bh h x v = 0
  · simp [hv]; ring
  · simp [hv]

/-- **Gauss 和平方根界**：`|S_n| ≤ 2^h · √q`（`q = 2^n`，`h ≥ 1`）。 -/
theorem gauss_sum_bound (hn : n ≠ 0) (h : ℕ) (hh : 1 ≤ h) :
    |∑ x : GaloisField 2 n, epsR (Qh h x)|
      ≤ (2 : ℝ) ^ h * Real.sqrt (Fintype.card (GaloisField 2 n)) := by
  set q : ℝ := (Fintype.card (GaloisField 2 n) : ℝ) with hq
  have hqpos : 0 < q := by
    rw [hq]; exact_mod_cast Fintype.card_pos
  have hS_le : |∑ x : GaloisField 2 n, epsR (Qh h x)| ≤ q := by
    calc |∑ x : GaloisField 2 n, epsR (Qh h x)|
        ≤ ∑ x : GaloisField 2 n, |epsR (Qh h x)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _x : GaloisField 2 n, (1 : ℝ) := Finset.sum_congr rfl fun x _ => epsR_abs _
      _ = q := by simp [hq]
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card (p := 2) (n := n) hn
  by_cases hge : n ≤ h
  · have h2 : q ≤ (2 : ℝ) ^ h := by
      rw [hq, hcard]
      have hnat : 2 ^ n ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hge
      calc ((2 ^ n : ℕ) : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (2 : ℝ) ^ h := by push_cast; ring
    have hq1 : (1 : ℝ) ≤ q := by
      rw [hq, hcard]
      push_cast
      calc (1 : ℝ) = (1 : ℝ) ^ n := (one_pow n).symm
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hs1 : (1 : ℝ) ≤ Real.sqrt q := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hq1
    calc |∑ x : GaloisField 2 n, epsR (Qh h x)| ≤ q := hS_le
      _ ≤ (2 : ℝ) ^ h := h2
      _ = (2 : ℝ) ^ h * 1 := by ring
      _ ≤ (2 : ℝ) ^ h * Real.sqrt q := by
          exact mul_le_mul_of_nonneg_left hs1 (by positivity)
      _ = (2 : ℝ) ^ h * Real.sqrt (Fintype.card (GaloisField 2 n)) := by rw [hq]
  · push_neg at hge
    have hlt : h < n := hge
    have hroot : (Finset.univ.filter (fun v : GaloisField 2 n => v ^ 2 ^ (2 * h) = v)).card
        ≤ 2 ^ (2 * h) := root_card_le hh
    have hRsub : (Finset.univ.filter (fun v : GaloisField 2 n => ∀ x, Bh h x v = 0))
        ⊆ (Finset.univ.filter (fun v : GaloisField 2 n => v ^ 2 ^ (2 * h) = v)) := by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ _, radical_subset_root hlt v hv.2⟩
    have hRcard : ((Finset.univ.filter (fun v : GaloisField 2 n => ∀ x, Bh h x v = 0)).card : ℝ)
        ≤ (2 : ℝ) ^ (2 * h) := by
      have h1 : (Finset.univ.filter (fun v : GaloisField 2 n => ∀ x, Bh h x v = 0)).card
          ≤ 2 ^ (2 * h) := le_trans (Finset.card_le_card hRsub) hroot
      calc ((Finset.univ.filter (fun v : GaloisField 2 n => ∀ x, Bh h x v = 0)).card : ℝ)
          ≤ ((2 ^ (2 * h) : ℕ) : ℝ) := by exact_mod_cast h1
        _ = (2 : ℝ) ^ (2 * h) := by push_cast; ring
    have hsq : (∑ x : GaloisField 2 n, epsR (Qh h x)) * (∑ x : GaloisField 2 n, epsR (Qh h x))
        = q * ∑ v : GaloisField 2 n,
            epsR (Qh h v) * (if (∀ x, Bh h x v = 0) then (1 : ℝ) else 0) := by
      rw [sq_sum_eq h, hq]
    have habssum :
        |∑ v : GaloisField 2 n,
            epsR (Qh h v) * (if (∀ x, Bh h x v = 0) then (1 : ℝ) else 0)|
          ≤ (2 : ℝ) ^ (2 * h) := by
      have h1 := Finset.abs_sum_le_sum_abs (s := Finset.univ)
        (f := fun v : GaloisField 2 n =>
          epsR (Qh h v) * (if (∀ x, Bh h x v = 0) then (1 : ℝ) else 0))
      have h2 : ∀ v : GaloisField 2 n,
          |epsR (Qh h v) * (if (∀ x, Bh h x v = 0) then (1 : ℝ) else 0)|
            = (if (∀ x, Bh h x v = 0) then (1 : ℝ) else 0) := by
        intro v
        by_cases hv : ∀ x, Bh h x v = 0
        · rw [if_pos hv, mul_one, epsR_abs]
        · rw [if_neg hv, mul_zero, abs_zero]
      calc |∑ v : GaloisField 2 n,
              epsR (Qh h v) * (if (∀ x, Bh h x v = 0) then (1 : ℝ) else 0)|
          ≤ ∑ v : GaloisField 2 n,
              |epsR (Qh h v) * (if (∀ x, Bh h x v = 0) then (1 : ℝ) else 0)| := h1
        _ = ∑ v : GaloisField 2 n,
              (if (∀ x, Bh h x v = 0) then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun v _ => h2 v
        _ = ((Finset.univ.filter (fun v : GaloisField 2 n => ∀ x, Bh h x v = 0)).card : ℝ) := by
            rw [Finset.sum_boole]
        _ ≤ (2 : ℝ) ^ (2 * h) := hRcard
    have hS2 : |∑ x : GaloisField 2 n, epsR (Qh h x)| ^ 2 ≤ q * (2 : ℝ) ^ (2 * h) := by
      have h1 : |∑ x : GaloisField 2 n, epsR (Qh h x)| ^ 2
          = (∑ x : GaloisField 2 n, epsR (Qh h x)) * (∑ x : GaloisField 2 n, epsR (Qh h x)) := by
        rw [sq_abs, sq]
      rw [h1, hsq]
      have hsum_le : (∑ v : GaloisField 2 n,
            epsR (Qh h v) * (if (∀ x, Bh h x v = 0) then (1 : ℝ) else 0))
          ≤ |∑ v : GaloisField 2 n,
            epsR (Qh h v) * (if (∀ x, Bh h x v = 0) then (1 : ℝ) else 0)| := le_abs_self _
      calc q * (∑ v : GaloisField 2 n,
              epsR (Qh h v) * (if (∀ x, Bh h x v = 0) then (1 : ℝ) else 0))
          ≤ q * |∑ v : GaloisField 2 n,
              epsR (Qh h v) * (if (∀ x, Bh h x v = 0) then (1 : ℝ) else 0)| :=
            mul_le_mul_of_nonneg_left hsum_le hqpos.le
        _ ≤ q * (2 : ℝ) ^ (2 * h) := mul_le_mul_of_nonneg_left habssum hqpos.le
    have hsq' : (2 : ℝ) ^ (2 * h) = ((2 : ℝ) ^ h) ^ 2 := by
      rw [show 2 * h = h * 2 from by ring, pow_mul]
    calc |∑ x : GaloisField 2 n, epsR (Qh h x)|
        = Real.sqrt (|∑ x : GaloisField 2 n, epsR (Qh h x)| ^ 2) :=
          (Real.sqrt_sq (abs_nonneg _)).symm
      _ ≤ Real.sqrt (q * (2 : ℝ) ^ (2 * h)) := Real.sqrt_le_sqrt hS2
      _ = (2 : ℝ) ^ h * Real.sqrt q := by
          rw [hsq', Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          ring
      _ = (2 : ℝ) ^ h * Real.sqrt (Fintype.card (GaloisField 2 n)) := by rw [hq]

end ArtinSchreier
end FormalDerivativeRiemann
