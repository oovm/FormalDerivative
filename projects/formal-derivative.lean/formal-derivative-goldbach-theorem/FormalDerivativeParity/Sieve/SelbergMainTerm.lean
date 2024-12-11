import FormalDerivativeParity.Sieve.DifferencePairSieve
import Mathlib.Tactic

/-!
# Selberg 筛的主项：显式截断权与对角化恒等式

固定筛样本 `𝒜 = {n (n+h) | A ≤ n ≤ B}` 与筛素数集 `{3 ≤ p ≤ z}`，记 `P = P(z)`、
`g = selbergTerms`（满足 `g(p) = ν(p)/(1 - ν(p))`）。本模块构造显式截断权：

    I = {d | P | d ≤ z},          G = Σ_{d ∈ I} g(d),
    y_l = μ(l) g(l) / G  (l ∈ I),  y_l = 0 (l ∉ I),
    w_d = ν(d)^{-1} Σ_{e ∈ I, d | e} μ(e/d) y_e.

它们是 `Λ²` 筛的底层权，且满足

* `selbergW_one`：`w_1 = 1`（上界筛的必要条件）；
* `selbergW_inversion`：对每个 `l | P`，
  `Σ_{d | P} [l | d] ν(d) w_d = y_l`（截断格上的 Möbius 反演）；

于是对角化恒等式 `mainSum_lambdaSquared_eq_sum_mul_sum_sq` 给出

    mainSum (lambdaSquared w) = Σ_l g(l)^{-1} y_l² = (1/G²) Σ_{l ∈ I} g(l) = 1/G.

**这是主项的精确值**（不是估计）。`G` 是显式的有限和；把它换成
`≫ (log z)² / S(h)` 的解析下界是后续模块（Mertens 型输入）的事。
-/

namespace FormalDerivativeParity

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

set_option linter.style.haveILetI false

/-- Möbius 除数和：`Σ_{d | n} μ(d) = [n = 1]`。 -/
theorem sum_divisors_moebius_eq (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.coe_mul_zeta_apply
    (f := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) (x := n)
  rw [ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ)] at h
  simpa [ArithmeticFunction.one_apply] using h.symm

/-- 只保留 `d` 被 `l` 整除的项：`Σ_{d | n, l | d} μ(n/d) = [n = l]`。 -/
theorem sum_divisors_filter_moebius_div {l n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors.filter (fun d => l ∣ d), (ArithmeticFunction.moebius (n / d) : ℝ))
      = if n = l then 1 else 0 := by
  classical
  by_cases hl : l ∣ n
  · have hl0 : 0 < l := Nat.pos_of_dvd_of_pos hl (Nat.pos_of_ne_zero hn)
    have hnm : n = l * (n / l) := (Nat.mul_div_cancel' hl).symm
    have hnl0 : n / l ≠ 0 := by
      rintro h
      rw [hnm, h, mul_zero] at hn
      exact hn rfl
    have hset : n.divisors.filter (fun d => l ∣ d) = (n / l).divisors.image (fun m => l * m) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨⟨hdn, -⟩, hld⟩
        have hdm : d = l * (d / l) := (Nat.mul_div_cancel' hld).symm
        refine ⟨d / l, ⟨?_, ?_⟩, hdm.symm⟩
        · have h1 : l * (d / l) ∣ l * (n / l) := by
            rw [← hdm, ← hnm]
            exact hdn
          exact (Nat.mul_dvd_mul_iff_left hl0).mp h1
        · rintro h0
          exact hnl0 h0
      · rintro ⟨m, ⟨hmn, hm0⟩, rfl⟩
        refine ⟨⟨?_, hn⟩, dvd_mul_right l m⟩
        rw [hnm]
        exact mul_dvd_mul_left l hmn
    rw [hset, Finset.sum_image (fun a _ b _ h => Nat.mul_left_cancel hl0 h)]
    have hdiv : ∀ m ∈ (n / l).divisors, n / (l * m) = (n / l) / m := by
      intro m _
      rw [Nat.div_div_eq_div_mul]
    have hsum : (∑ m ∈ (n / l).divisors, (ArithmeticFunction.moebius (n / (l * m)) : ℝ))
        = ∑ m ∈ (n / l).divisors, (ArithmeticFunction.moebius ((n / l) / m) : ℝ) := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [hdiv m hm]
    rw [hsum, Nat.sum_div_divisors (n := n / l)
      (f := fun x => (ArithmeticFunction.moebius x : ℝ)), sum_divisors_moebius_eq]
    by_cases h1 : n / l = 1
    · have hn_eq : n = l := by rw [hnm, h1, mul_one]
      rw [if_pos h1, if_pos hn_eq]
    · have hn_ne : n ≠ l := by
        intro h
        apply h1
        rw [h, Nat.div_self hl0]
      rw [if_neg h1, if_neg hn_ne]
  · have hset : n.divisors.filter (fun d => l ∣ d) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro d hd hld
      exact hl (hld.trans (Nat.mem_divisors.mp hd).1)
    rw [hset, Finset.sum_empty]
    have : n ≠ l := by rintro rfl; exact hl dvd_rfl
    rw [if_neg this]

section MainTerm

/-- Selberg 分母的指标集合 `I = {d | P | d ≤ z}`。 -/
def selbergIdx (z : ℕ) : Finset ℕ :=
  (Nat.divisors (sieveModulus z)).filter (fun d => d ≤ z)

theorem mem_selbergIdx {z d : ℕ} :
    d ∈ selbergIdx z ↔ d ∣ sieveModulus z ∧ d ≤ z := by
  rw [selbergIdx, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, sieveModulus_ne_zero z⟩, h2⟩

/-- Selberg 分母 `G = Σ_{d ∈ I} g(d)`。 -/
noncomputable def selbergG (h A B z : ℕ) : ℝ :=
  ∑ d ∈ selbergIdx z, (diffSieve h A B z).selbergTerms d

/-- 目标序列 `y_l = μ(l) g(l)/G`（`l ∈ I`），`I` 外取 `0`。 -/
noncomputable def selbergY (h A B z e : ℕ) : ℝ :=
  if e ∈ selbergIdx z then
    (ArithmeticFunction.moebius e : ℝ) * (diffSieve h A B z).selbergTerms e / selbergG h A B z
  else 0

/-- `Λ²` 筛的底层权 `w_d = ν(d)^{-1} Σ_{e ∈ I, d | e} μ(e/d) y_e`。 -/
noncomputable def selbergW (h A B z d : ℕ) : ℝ :=
  ((diffSieve h A B z).nu d)⁻¹ *
    ∑ e ∈ (selbergIdx z).filter (fun e => d ∣ e),
      (ArithmeticFunction.moebius (e / d) : ℝ) * selbergY h A B z e

theorem selbergIdx_one_mem {z : ℕ} (hz : 1 ≤ z) : 1 ∈ selbergIdx z := by
  rw [mem_selbergIdx]
  exact ⟨one_dvd _, hz⟩

theorem selbergY_eq {h A B z e : ℕ} (he : e ∈ selbergIdx z) :
    selbergY h A B z e
      = (ArithmeticFunction.moebius e : ℝ) * (diffSieve h A B z).selbergTerms e
        / selbergG h A B z := by
  rw [selbergY, if_pos he]

theorem selbergY_eq_zero {h A B z e : ℕ} (he : e ∉ selbergIdx z) :
    selbergY h A B z e = 0 := by
  rw [selbergY, if_neg he]

/-- `G > 0`：`I` 非空且每项为正。 -/
theorem selbergG_pos {h A B z : ℕ} (hz : 1 ≤ z) : 0 < selbergG h A B z := by
  rw [selbergG]
  refine Finset.sum_pos' (fun d hd => (BoundingSieve.selbergTerms_pos
    (s := diffSieve h A B z) (mem_selbergIdx.mp hd).1).le) ⟨1, selbergIdx_one_mem hz, ?_⟩
  rw [BoundingSieve.selbergTerms_apply]
  have h1 : (diffSieve h A B z).nu 1 = 1 := (pairNu_isMultiplicative h).map_one
  rw [h1, Nat.primeFactors_one, Finset.prod_empty, mul_one]
  norm_num

/-- **上界筛条件**：`w_1 = 1`。 -/
theorem selbergW_one {h A B z : ℕ} (hz : 1 ≤ z) : selbergW h A B z 1 = 1 := by
  classical
  have hG := selbergG_pos (h := h) (A := A) (B := B) hz
  have hGne : selbergG h A B z ≠ 0 := hG.ne'
  have hnu1 : (diffSieve h A B z).nu 1 = 1 := (pairNu_isMultiplicative h).map_one
  have hfilter : (selbergIdx z).filter (fun e => 1 ∣ e) = selbergIdx z := by
    apply Finset.filter_true_of_mem
    intro e _
    exact one_dvd e
  rw [selbergW, hnu1, inv_one, one_mul, hfilter]
  have hstep : ∀ e ∈ selbergIdx z,
      (ArithmeticFunction.moebius (e / 1) : ℝ) * selbergY h A B z e
        = (diffSieve h A B z).selbergTerms e / selbergG h A B z := by
    intro e he
    rw [Nat.div_one, selbergY_eq he]
    have hsf : Squarefree e :=
      Squarefree.squarefree_of_dvd (mem_selbergIdx.mp he).1 (sieveModulus_squarefree z)
    have hsq : (ArithmeticFunction.moebius e : ℝ) ^ 2 = 1 := by
      have h := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
      exact_mod_cast h
    have h1 : (ArithmeticFunction.moebius e : ℝ) * (ArithmeticFunction.moebius e : ℝ) = 1 := by
      rw [← sq]; exact hsq
    calc (ArithmeticFunction.moebius e : ℝ)
          * ((ArithmeticFunction.moebius e : ℝ) * (diffSieve h A B z).selbergTerms e
            / selbergG h A B z)
        = ((ArithmeticFunction.moebius e : ℝ) * (ArithmeticFunction.moebius e : ℝ))
            * (diffSieve h A B z).selbergTerms e / selbergG h A B z := by
          field_simp
      _ = (diffSieve h A B z).selbergTerms e / selbergG h A B z := by rw [h1, one_mul]
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_div]
  exact div_self hGne

/-- **Möbius 反演**：对每个 `l | P`，`Σ_{d | P} [l ∣ d] ν(d) w_d = y_l`。 -/
theorem selbergW_inversion {h A B z l : ℕ} (hl : l ∣ sieveModulus z) :
    ∑ d ∈ Nat.divisors (sieveModulus z),
        (if l ∣ d then (diffSieve h A B z).nu d * selbergW h A B z d else 0)
      = selbergY h A B z l := by
  classical
  have hP0 : sieveModulus z ≠ 0 := sieveModulus_ne_zero z
  -- 第一步：把 `w` 代入，逐项化为二重和
  have hterm : ∀ d ∈ (Nat.divisors (sieveModulus z)).filter (fun d => l ∣ d),
      (diffSieve h A B z).nu d * selbergW h A B z d
        = ∑ e ∈ (selbergIdx z).filter (fun e => d ∣ e),
            (ArithmeticFunction.moebius (e / d) : ℝ) * selbergY h A B z e := by
    intro d hd
    have hdP : d ∣ sieveModulus z := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hnu : (diffSieve h A B z).nu d ≠ 0 := BoundingSieve.nu_ne_zero hdP
    rw [selbergW, ← mul_assoc, mul_inv_cancel₀ hnu, one_mul]
  rw [← Finset.sum_filter, Finset.sum_congr rfl hterm]
  -- 第二步：内层过滤器换成指示函数，再交换求和
  have hstep1 : ∀ d ∈ (Nat.divisors (sieveModulus z)).filter (fun d => l ∣ d),
      (∑ e ∈ (selbergIdx z).filter (fun e => d ∣ e),
          (ArithmeticFunction.moebius (e / d) : ℝ) * selbergY h A B z e)
        = ∑ e ∈ selbergIdx z,
            (if d ∣ e then (ArithmeticFunction.moebius (e / d) : ℝ) * selbergY h A B z e
              else 0) := by
    intro d _
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
  -- 第三步：内层是完整的 Möbius 和
  have hstep2 : ∀ e ∈ selbergIdx z,
      (∑ d ∈ (Nat.divisors (sieveModulus z)).filter (fun d => l ∣ d),
          (if d ∣ e then (ArithmeticFunction.moebius (e / d) : ℝ) * selbergY h A B z e
            else 0))
        = (if e = l then 1 else 0) * selbergY h A B z e := by
    intro e he
    have heP : e ∣ sieveModulus z := (mem_selbergIdx.mp he).1
    have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hP0 heP
    have h1 : (∑ d ∈ (Nat.divisors (sieveModulus z)).filter (fun d => l ∣ d),
          (if d ∣ e then (ArithmeticFunction.moebius (e / d) : ℝ) * selbergY h A B z e
            else 0))
        = (∑ d ∈ (Nat.divisors (sieveModulus z)).filter (fun d => l ∣ d),
            (if d ∣ e then (ArithmeticFunction.moebius (e / d) : ℝ) else 0))
          * selbergY h A B z e := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      by_cases hde : d ∣ e
      · rw [if_pos hde, if_pos hde]
      · rw [if_neg hde, if_neg hde, zero_mul]
    have h2 : (∑ d ∈ (Nat.divisors (sieveModulus z)).filter (fun d => l ∣ d),
          (if d ∣ e then (ArithmeticFunction.moebius (e / d) : ℝ) else 0))
        = (∑ d ∈ e.divisors.filter (fun d => l ∣ d),
            (ArithmeticFunction.moebius (e / d) : ℝ)) := by
      have hset : (Nat.divisors (sieveModulus z)).filter (fun d => l ∣ d ∧ d ∣ e)
          = e.divisors.filter (fun d => l ∣ d) := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨-, -⟩, h1, h2⟩
          exact ⟨⟨h2, he0⟩, h1⟩
        · rintro ⟨⟨hde, -⟩, h1⟩
          exact ⟨⟨hde.trans heP, hP0⟩, h1, hde⟩
      rw [← Finset.sum_filter, Finset.filter_filter, hset]
    rw [h1, h2, sum_divisors_filter_moebius_div he0]
  rw [Finset.sum_congr rfl hstep2]
  -- 第四步：只剩 `[e = l] y_e`
  by_cases hlI : l ∈ selbergIdx z
  · rw [Finset.sum_eq_single l]
    · simp
    · intro e _ hel
      rw [if_neg hel, zero_mul]
    · intro hlnot
      exact absurd hlI hlnot
  · rw [selbergY_eq_zero hlI]
    refine Finset.sum_eq_zero (fun e he => ?_)
    have hel : e ≠ l := by rintro rfl; exact hlI he
    rw [if_neg hel, zero_mul]

/-- **主项精确值**：`mainSum (Λ² w) = 1/G`。 -/
theorem mainSum_selbergW {h A B z : ℕ} (hz : 1 ≤ z) :
    (diffSieve h A B z).mainSum (BoundingSieve.lambdaSquared (selbergW h A B z))
      = (selbergG h A B z)⁻¹ := by
  classical
  have hG := selbergG_pos (h := h) (A := A) (B := B) hz
  have hGne : selbergG h A B z ≠ 0 := hG.ne'
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq,
    show (diffSieve h A B z).prodPrimes = sieveModulus z from rfl]
  -- 内层和换成 `y_l`
  have hstep : ∀ l ∈ Nat.divisors (sieveModulus z),
      (∑ d ∈ Nat.divisors (sieveModulus z),
          (if l ∣ d then (diffSieve h A B z).nu d * selbergW h A B z d else 0))
        = selbergY h A B z l := by
    intro l hl
    exact selbergW_inversion (Nat.mem_divisors.mp hl).1
  have hmid : (∑ l ∈ Nat.divisors (sieveModulus z),
        ((BoundingSieve.selbergTerms (s := diffSieve h A B z)) l)⁻¹ *
          (∑ d ∈ Nat.divisors (sieveModulus z),
            (if l ∣ d then (diffSieve h A B z).nu d * selbergW h A B z d else 0)) ^ 2)
      = ∑ l ∈ Nat.divisors (sieveModulus z),
          (((diffSieve h A B z).selbergTerms l))⁻¹ * (selbergY h A B z l) ^ 2 := by
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [hstep l hl]
  rw [hmid]
  -- 只剩 `Σ_{l ∈ I} g_l^{-1} (μ_l g_l / G)²`
  have hsub : selbergIdx z ⊆ Nat.divisors (sieveModulus z) := by
    intro l hl
    exact Nat.mem_divisors.mpr ⟨(mem_selbergIdx.mp hl).1, sieveModulus_ne_zero z⟩
  have hsupp : ∀ l ∈ Nat.divisors (sieveModulus z), l ∉ selbergIdx z →
      (((diffSieve h A B z).selbergTerms l))⁻¹ * (selbergY h A B z l) ^ 2 = 0 := by
    intro l _ hlnot
    rw [selbergY_eq_zero hlnot]
    ring
  rw [← Finset.sum_subset hsub hsupp]
  have hstep2 : ∀ l ∈ selbergIdx z,
      (((diffSieve h A B z).selbergTerms l))⁻¹ * (selbergY h A B z l) ^ 2
        = (diffSieve h A B z).selbergTerms l / (selbergG h A B z) ^ 2 := by
    intro l hl
    have hlP : l ∣ sieveModulus z := (mem_selbergIdx.mp hl).1
    have hsf : Squarefree l :=
      Squarefree.squarefree_of_dvd hlP (sieveModulus_squarefree z)
    have hsq : (ArithmeticFunction.moebius l : ℝ) ^ 2 = 1 := by
      have h := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
      exact_mod_cast h
    have hgne : (diffSieve h A B z).selbergTerms l ≠ 0 :=
      (BoundingSieve.selbergTerms_pos hlP).ne'
    rw [selbergY_eq hl, div_pow, mul_pow, hsq, one_mul]
    field_simp
  rw [Finset.sum_congr rfl hstep2, ← Finset.sum_div]
  rw [div_eq_iff (pow_ne_zero 2 hGne)]
  have hGG : (selbergG h A B z)⁻¹ * (selbergG h A B z) ^ 2 = selbergG h A B z := by
    field_simp
  rw [hGG, selbergG]

end MainTerm

end FormalDerivativeParity
