import Mathlib.RingTheory.Polynomial.Resultant.Basic
import FormalDerivativeRiemann.HyperellipticTower

set_option maxHeartbeats 1000000
set_option autoImplicit false

/-!
# 二次特征多项式的 L 级数：系数在 `n ≥ deg D` 处消失

设 `F` 是奇特征有限域，`D ∈ F[X]` 首一、`deg D = d` 为奇数。定义
（初等）二次特征
`χ_D(f) = quadraticChar F (res(D, f))`（`f` 首一）。

本文件证明 **Dirichlet 系数在 `n ≥ d` 处为零**：

`Σ_{f 首一, deg f = n} χ_D(f) = 0`（`n ≥ d`），

于是 `L(u) = Σ_n A_n u^n` 是次数 `≤ d-1 = 2g` 的多项式（`g = (d-1)/2`）。

证明分三步：

1. `resultant_add_mul_of_monic`：`f = r + D·h`（`deg r < d`）时
   `res(D, f) = res(D, r)`（用 `resultant_add_mul_right` 与
   `resultant_add_right_deg`，后者把放大的次数参数还原，因 `D` 首一
   使 `D.coeff d = 1`）；
2. `monicParamEquiv`：首一 `n` 次多项式 ↔ `(r, h)`（`deg r < d`、
   `h` 首一 `n-d` 次），由 `modByMonic_add_div` 给出；
3. 缩放：取非平方元 `c`（`quadraticChar F c = -1`），则
   `r ↦ C c · r` 是 `deg < d` 上的双射，且
   `res(D, C c · r) = c^d · res(D, r)`，`χ(c^d) = χ(c)^d = -1`（`d` 奇），
   故 `Σ_r χ(res(D, r)) = 0`，从而 `A_n = q^{n-d}·0 = 0`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section ResultantReduction

variable {D : F[X]} {d : ℕ}

/-- `f = r + D·h`（`deg r < d = deg D`、`h ≠ 0`）时 `res(D, f) = res(D, r)`。 -/
theorem resultant_add_mul_of_monic (hD : D.Monic) (hd : D.natDegree = d)
    {r h : F[X]} (hr : r.natDegree < d) (hh : h ≠ 0) :
    Polynomial.resultant D (r + D * h) = Polynomial.resultant D r := by
  have hDne : D ≠ 0 := hD.ne_zero
  -- 次数：`deg (r + D·h) = d + deg h`
  have hDh : (D * h).natDegree = d + h.natDegree := by
    rw [Polynomial.natDegree_mul hDne hh, hd]
  have hlt : r.natDegree < (D * h).natDegree := by
    rw [hDh]
    omega
  have hfdeg : (r + D * h).natDegree = d + h.natDegree := by
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hDh]
  -- 第一步：`res(D, r + D·h) = res(D, r)`（同一放大次数参数）
  have hmain := Polynomial.resultant_add_mul_right D r h d ((r + D * h).natDegree)
    (by rw [hfdeg]; omega) (by rw [hd])
  -- 第二步：放大次数参数还原（`D.coeff d = 1`）
  have hstep : Polynomial.resultant D r d ((r + D * h).natDegree)
      = Polynomial.resultant D r d r.natDegree := by
    have hk : (r + D * h).natDegree = r.natDegree + ((r + D * h).natDegree - r.natDegree) :=
      (Nat.add_sub_cancel' (by omega)).symm
    rw [hk, Polynomial.resultant_add_right_deg D r d r.natDegree
      ((r + D * h).natDegree - r.natDegree) (le_refl r.natDegree)]
    have hc : D.coeff d = 1 := by
      rw [← hd]
      exact hD.coeff_natDegree
    rw [hc, one_pow, one_mul]
  -- 组装：默认次数参数即 `d`、`r.natDegree`
  calc Polynomial.resultant D (r + D * h)
      = Polynomial.resultant D (r + D * h) d ((r + D * h).natDegree) := by
        simp only [Polynomial.resultant]
        rw [← hd]
    _ = Polynomial.resultant D r d ((r + D * h).natDegree) := hmain
    _ = Polynomial.resultant D r d r.natDegree := hstep
    _ = Polynomial.resultant D r := by
        simp only [Polynomial.resultant]
        rw [← hd]

end ResultantReduction

/-! ## 首一多项式的参数化与计数 -/

section Param

variable {D : F[X]} {d : ℕ}

/-- 首一 `n` 次多项式的个数是 `q^n`。 -/
noncomputable instance instFintypeMonicNatDegree (n : ℕ) :
    Fintype {f : F[X] // f.Monic ∧ f.natDegree = n} :=
  Fintype.ofEquiv (Polynomial.degreeLT F n) (Polynomial.monicEquivDegreeLT (R := F) n).symm

theorem card_monic_natDegree (n : ℕ) :
    Fintype.card {f : F[X] // f.Monic ∧ f.natDegree = n} = Fintype.card F ^ n := by
  rw [Fintype.card_congr (Polynomial.monicEquivDegreeLT (R := F) n),
    Param.card_degreeLT]

/-- 商多项式的首一性与次数：`f` 首一 `n` 次、`D` 首一 `d` 次（`n ≥ d`）⇒
`f /ₘ D` 首一 `n-d` 次。 -/
theorem monic_divByMonic {n : ℕ} (hD : D.Monic) (hd : D.natDegree = d) (hd1 : 1 ≤ d)
    {f : F[X]} (hf : f.Monic) (hfn : f.natDegree = n) (hn : d ≤ n) :
    (f /ₘ D).Monic ∧ (f /ₘ D).natDegree = n - d := by
  have hDne : D ≠ 0 := hD.ne_zero
  have hD1 : D ≠ 1 := by
    rintro rfl
    rw [Polynomial.natDegree_one] at hd
    omega
  set r := f %ₘ D with hr
  set q := f /ₘ D with hq
  have hsplit : r + D * q = f := Polynomial.modByMonic_add_div f D
  have hrdeg : r.natDegree < d := by
    rw [← hd]
    exact Polynomial.natDegree_modByMonic_lt f hD hD1
  have hfr : r.natDegree < f.natDegree := by
    rw [hfn]
    omega
  have hDq : D * q = f - r := by
    rw [← hsplit]
    ring
  have hdeg : (D * q).natDegree = n := by
    rw [hDq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hfr, hfn]
  have hqne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero, Polynomial.natDegree_zero] at hdeg
    omega
  have hqdeg : q.natDegree = n - d := by
    have hmul := Polynomial.natDegree_mul hDne hqne
    rw [hd, hdeg] at hmul
    omega
  have hmon : (D * q).Monic := by
    have hfn' : f.coeff n = 1 := by
      rw [← hfn]
      exact hf.coeff_natDegree
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hDq, Polynomial.coeff_sub,
      hfn', Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < n), sub_zero]
  exact ⟨hD.of_mul_monic_left hmon, hqdeg⟩

/-- `r + D·h` 的首一性（`deg r < d`、`h` 首一）。 -/
theorem monic_add_mul_monic (hD : D.Monic) (hd : D.natDegree = d) {n : ℕ} (hn : d ≤ n)
    (q : Polynomial.degreeLT F d × {h : F[X] // h.Monic ∧ h.natDegree = n - d}) :
    (q.1.1 + D * q.2.1).Monic := by
  have hDhdeg : (D * q.2.1).natDegree = n := by
    rw [Polynomial.natDegree_mul hD.ne_zero q.2.2.1.ne_zero, hd, q.2.2.2,
      Nat.add_sub_cancel' hn]
  have hrdeg : q.1.1.degree < (D * q.2.1).degree := by
    have h1 : q.1.1.degree < (d : WithBot ℕ) := Polynomial.mem_degreeLT.mp q.1.2
    have h2 : (D * q.2.1).degree = (n : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hD.ne_zero q.2.2.1.ne_zero), hDhdeg]
    rw [h2]
    exact lt_of_lt_of_le h1 (Nat.cast_le.mpr hn)
  exact Monic.add_of_right (hD.mul q.2.2.1) hrdeg

/-- `r + D·h` 的次数是 `n`。 -/
theorem natDegree_add_mul_monic (hD : D.Monic) (hd : D.natDegree = d) (hd1 : 1 ≤ d) {n : ℕ} (hn : d ≤ n)
    (q : Polynomial.degreeLT F d × {h : F[X] // h.Monic ∧ h.natDegree = n - d}) :
    (q.1.1 + D * q.2.1).natDegree = n := by
  have hDhdeg : (D * q.2.1).natDegree = n := by
    rw [Polynomial.natDegree_mul hD.ne_zero q.2.2.1.ne_zero, hd, q.2.2.2,
      Nat.add_sub_cancel' hn]
  have hrdeg : q.1.1.natDegree < (D * q.2.1).natDegree := by
    have h1 : q.1.1.natDegree < d := by
      rcases eq_or_ne q.1.1 0 with h0 | h0
      · rw [h0, Polynomial.natDegree_zero]
        omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp q.1.2)
    rw [hDhdeg]
    exact lt_of_lt_of_le h1 hn
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hrdeg, hDhdeg]

/-- `(r, h)`（`deg r < d`、`h` 首一 `n-d` 次）对应的首一 `n` 次多项式 `r + D·h`。 -/
noncomputable def monicVal (hD : D.Monic) (hd : D.natDegree = d) (hd1 : 1 ≤ d) {n : ℕ}
    (hn : d ≤ n) (q : Polynomial.degreeLT F d × {h : F[X] // h.Monic ∧ h.natDegree = n - d}) :
    {f : F[X] // f.Monic ∧ f.natDegree = n} :=
  ⟨q.1.1 + D * q.2.1, monic_add_mul_monic hD hd hn q, natDegree_add_mul_monic hD hd hd1 hn q⟩

/-- **首一多项式的参数化**：首一 `n` 次多项式 ↔ `(r, h)`，其中 `deg r < d`、
`h` 首一 `n-d` 次（`D` 首一、`deg D = d ≤ n`）。 -/
noncomputable def monicParamEquiv (hD : D.Monic) (hd : D.natDegree = d) (hd1 : 1 ≤ d) {n : ℕ}
    (hn : d ≤ n) :
    {f : F[X] // f.Monic ∧ f.natDegree = n} ≃
      Polynomial.degreeLT F d × {h : F[X] // h.Monic ∧ h.natDegree = n - d} where
  toFun f :=
    (⟨f.1 %ₘ D, by
        have hD1 : D ≠ 1 := by
          rintro rfl
          rw [Polynomial.natDegree_one] at hd
          omega
        exact Polynomial.mem_degreeLT.mpr (by
          rw [← hd, ← Polynomial.degree_eq_natDegree hD.ne_zero]
          exact Polynomial.degree_lt_degree (Polynomial.natDegree_modByMonic_lt f.1 hD hD1))⟩,
      ⟨f.1 /ₘ D, by
        have hq := monic_divByMonic hD hd hd1 f.2.1 f.2.2 hn
        exact ⟨hq.1, hq.2⟩⟩)
  invFun := monicVal hD hd hd1 hn
  left_inv f := by
    apply Subtype.ext
    show f.1 %ₘ D + D * (f.1 /ₘ D) = f.1
    exact Polynomial.modByMonic_add_div f.1 D
  right_inv q := by
    obtain ⟨⟨r, hr⟩, ⟨h, hhm, hhd⟩⟩ := q
    have hdeg : r.degree < D.degree := by
      have h1 : r.degree < (d : WithBot ℕ) := Polynomial.mem_degreeLT.mp hr
      have h2 : D.degree = (d : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hD.ne_zero, hd]
      rw [h2]
      exact h1
    have huniq := Polynomial.div_modByMonic_unique h r hD ⟨rfl, hdeg⟩
    apply Prod.ext
    · apply Subtype.ext
      exact huniq.2
    · apply Subtype.ext
      exact huniq.1

/-- 乘非零常数在 `degreeLT F d` 上的双射。 -/
noncomputable def scaleEquiv (c : F) (hc : c ≠ 0) (d : ℕ) :
    Polynomial.degreeLT F d ≃ Polynomial.degreeLT F d where
  toFun r := ⟨Polynomial.C c * r.1, Polynomial.mem_degreeLT.mpr (by
    rw [Polynomial.degree_C_mul hc]
    exact Polynomial.mem_degreeLT.mp r.2)⟩
  invFun r := ⟨Polynomial.C c⁻¹ * r.1, Polynomial.mem_degreeLT.mpr (by
    rw [Polynomial.degree_C_mul (inv_ne_zero hc)]
    exact Polynomial.mem_degreeLT.mp r.2)⟩
  left_inv r := by
    apply Subtype.ext
    show Polynomial.C c⁻¹ * (Polynomial.C c * r.1) = r.1
    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, one_mul]
  right_inv r := by
    apply Subtype.ext
    show Polynomial.C c * (Polynomial.C c⁻¹ * r.1) = r.1
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, one_mul]

end Param

/-! ## 主定理：Dirichlet 系数在 `n ≥ d` 处消失 -/

section Vanishing

variable {D : F[X]} {d : ℕ}

/-- **二次特征 Dirichlet 系数在 `n ≥ d` 处为零**：对首一 `D`（`deg D = d` 奇）、
奇特征 `F`，`Σ_{f 首一, deg f = n} χ(res(D, f)) = 0`（`n ≥ d`）。
于是 `L(u) = Σ_n A_n u^n` 是次数 `≤ d-1 = 2g` 的多项式。 -/
theorem sum_quadChar_resultant_eq_zero {p : ℕ} [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (hD : D.Monic) (hd : D.natDegree = d) (hd1 : 1 ≤ d) (hodd : Odd d) {n : ℕ} (hn : d ≤ n) :
    ∑ f : {f : F[X] // f.Monic ∧ f.natDegree = n},
      quadraticChar F (Polynomial.resultant D f.1) = 0 := by
  classical
  -- 换元到 `(r, h)`
  have hchange : ∑ f : {f : F[X] // f.Monic ∧ f.natDegree = n},
        quadraticChar F (Polynomial.resultant D f.1)
      = ∑ q : Polynomial.degreeLT F d × {h : F[X] // h.Monic ∧ h.natDegree = n - d},
          quadraticChar F (Polynomial.resultant D (q.1.1 + D * q.2.1)) := by
    have h := Fintype.sum_equiv (monicParamEquiv hD hd hd1 hn).symm
      (fun q : Polynomial.degreeLT F d × {h : F[X] // h.Monic ∧ h.natDegree = n - d} =>
        quadraticChar F (Polynomial.resultant D (q.1.1 + D * q.2.1)))
      (fun f : {f : F[X] // f.Monic ∧ f.natDegree = n} =>
        quadraticChar F (Polynomial.resultant D f.1))
      (fun q => rfl)
    exact h.symm
  -- 内层和是常数
  have hinner : ∀ r : Polynomial.degreeLT F d,
      ∑ h : {h : F[X] // h.Monic ∧ h.natDegree = n - d},
        quadraticChar F (Polynomial.resultant D (r.1 + D * h.1))
      = (Fintype.card F ^ (n - d)) * quadraticChar F (Polynomial.resultant D r.1) := by
    intro r
    have hr : r.1.natDegree < d := by
      rcases eq_or_ne r.1 0 with h0 | h0
      · rw [h0, Polynomial.natDegree_zero]
        omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp r.2)
    have hconst : ∀ h : {h : F[X] // h.Monic ∧ h.natDegree = n - d},
        quadraticChar F (Polynomial.resultant D (r.1 + D * h.1))
          = quadraticChar F (Polynomial.resultant D r.1) := by
      intro h
      rw [resultant_add_mul_of_monic hD hd hr h.2.1.ne_zero]
    rw [Finset.sum_congr rfl (fun h _ => hconst h)]
    simp only [Finset.sum_const, Finset.card_univ, card_monic_natDegree, nsmul_eq_mul,
      Nat.cast_pow]
  -- 外层和：缩放使 `S = -S`
  have houter : ∑ r : Polynomial.degreeLT F d,
      quadraticChar F (Polynomial.resultant D r.1) = 0 := by
    have hk : ringChar F ≠ 2 := by
      rw [ringChar.eq (R := F) p]
      exact hp2
    obtain ⟨c, hc⟩ := quadraticChar_exists_neg_one (F := F) hk
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, quadraticChar_zero] at hc
      norm_num at hc
    have hbij : ∑ r : Polynomial.degreeLT F d,
          quadraticChar F (Polynomial.resultant D r.1)
        = ∑ r : Polynomial.degreeLT F d,
            quadraticChar F (Polynomial.resultant D (Polynomial.C c * r.1)) := by
      refine (Fintype.sum_equiv (scaleEquiv c hc0 d) _ _ (fun r => rfl)).symm
    have hneg : ∀ r : Polynomial.degreeLT F d,
        quadraticChar F (Polynomial.resultant D (Polynomial.C c * r.1))
          = -quadraticChar F (Polynomial.resultant D r.1) := by
      intro r
      have hres : Polynomial.resultant D (Polynomial.C c * r.1)
          = c ^ D.natDegree * Polynomial.resultant D r.1 := by
        simp only [Polynomial.resultant]
        rw [Polynomial.natDegree_C_mul hc0]
        exact Polynomial.resultant_C_mul_right D r.1 D.natDegree r.1.natDegree c
      have hcpow : quadraticChar F (c ^ d) = -1 := by
        have hpow : ∀ m : ℕ, quadraticChar F (c ^ m) = (quadraticChar F c) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ k ih =>
              rw [pow_succ, pow_succ,
                show quadraticChar F (c ^ k * c)
                    = quadraticChar F (c ^ k) * quadraticChar F c from
                  (quadraticChar F).map_mul _ _,
                ih]
        rw [hpow d, hc, hodd.neg_one_pow]
      calc quadraticChar F (Polynomial.resultant D (Polynomial.C c * r.1))
          = quadraticChar F (c ^ D.natDegree * Polynomial.resultant D r.1) := by rw [hres]
        _ = quadraticChar F (c ^ d) * quadraticChar F (Polynomial.resultant D r.1) := by
            rw [hd]
            exact (quadraticChar F).map_mul _ _
        _ = -quadraticChar F (Polynomial.resultant D r.1) := by rw [hcpow, neg_one_mul]
    have hSS : (∑ r : Polynomial.degreeLT F d,
        quadraticChar F (Polynomial.resultant D r.1))
        = -(∑ r : Polynomial.degreeLT F d,
            quadraticChar F (Polynomial.resultant D r.1)) := by
      calc (∑ r : Polynomial.degreeLT F d, quadraticChar F (Polynomial.resultant D r.1))
          = ∑ r : Polynomial.degreeLT F d,
              quadraticChar F (Polynomial.resultant D (Polynomial.C c * r.1)) := hbij
        _ = ∑ r : Polynomial.degreeLT F d,
              (-quadraticChar F (Polynomial.resultant D r.1)) :=
            Finset.sum_congr rfl (fun r _ => hneg r)
        _ = -(∑ r : Polynomial.degreeLT F d, quadraticChar F (Polynomial.resultant D r.1)) := by
            rw [Finset.sum_neg_distrib]
    linarith
  rw [hchange, Fintype.sum_prod_type, Finset.sum_congr rfl (fun r _ => hinner r),
    ← Finset.mul_sum, houter, mul_zero]

end Vanishing

/-! ## 亏格形式：`L` 至多 `2g` 次 -/

section GenusForm

variable {D : F[X]} {g : ℕ}

/-- **`L` 级数至多 `2g` 次**：`deg D = 2g+1` 时，系数在 `n ≥ 2g+1` 处消失。 -/
theorem sum_quadChar_resultant_eq_zero_genus {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp2 : p ≠ 2) (hD : D.Monic) (hd : D.natDegree = 2 * g + 1) {n : ℕ}
    (hn : 2 * g + 1 ≤ n) :
    ∑ f : {f : F[X] // f.Monic ∧ f.natDegree = n},
      quadraticChar F (Polynomial.resultant D f.1) = 0 :=
  sum_quadChar_resultant_eq_zero hp2 hD hd (by omega) ⟨g, rfl⟩ hn

end GenusForm

end FormalDerivativeRiemann
