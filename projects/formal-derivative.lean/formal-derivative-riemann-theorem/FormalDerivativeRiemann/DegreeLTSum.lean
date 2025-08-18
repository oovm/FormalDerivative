import FormalDerivativeRiemann.LInverseRoots
import FormalDerivativeRiemann.SplitHyperplaneEven
import Mathlib.RingTheory.Polynomial.Resultant.Basic

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `T = Σ_{deg r < d} η(res(r,D))` 与 `L(1)` 的关系

设 `F` 是有限域，`D ∈ F[X]` 首一、`deg D = d ≥ 1`。定义

`T := Σ_{r : degreeLT F d} η(res(r, D))`.

本文件证明蓝图（第三十轮）的关键分解

`T = (Σ_{c ≠ 0} η(c)^d) · L(1)`，`L(1) = Σ_{n<d} A_n`，

其中 `A_n = AQ (chiResC D) n`。

证明：`r = 0` 贡献 `η(0) = 0`；非零 `r` 按次数 `n` 分纤维，每个纤维通过
“首项系数 × 首一多项式”分解 `r = C c · r̃` 与
`{首一 n 次多项式} × F^×` 一一对应，再由结式缩放
`res(C c · r̃, D) = c^d · res(r̃, D)` 把 `η(c)^d` 提出来。

偶数次模时的用处：`d` 偶时 `Σ_{c≠0} η(c)^d = q − 1 ≠ 0`，故 `T = 0 ⟺ L(1) = 0`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## 首项系数分解：`r = C (lc r) · (C (lc r)⁻¹ r)` -/

section MonicScale

variable {d n : ℕ}

/-- 非零 `n` 次多项式的第 `n` 个系数非零。 -/
theorem coeff_natDegree_ne_zero {f : F[X]} (hf : f ≠ 0) (hn : f.natDegree = n) :
    f.coeff n ≠ 0 := by
  rw [← hn, Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr hf

/-- `C (lc r)⁻¹ · r` 首一。 -/
theorem monic_C_inv_coeff_mul {f : F[X]} (hf : f ≠ 0) (hn : f.natDegree = n) :
    (Polynomial.C (f.coeff n)⁻¹ * f).Monic := by
  have hc : f.coeff n ≠ 0 := coeff_natDegree_ne_zero hf hn
  rw [Polynomial.Monic, Polynomial.leadingCoeff,
    Polynomial.natDegree_C_mul (inv_ne_zero hc), hn, Polynomial.coeff_C_mul,
    inv_mul_cancel₀ hc]

/-- `C (lc r)⁻¹ · r` 的次数仍是 `n`。 -/
theorem natDegree_C_inv_coeff_mul {f : F[X]} (hf : f ≠ 0) (hn : f.natDegree = n) :
    (Polynomial.C (f.coeff n)⁻¹ * f).natDegree = n := by
  rw [Polynomial.natDegree_C_mul
    (inv_ne_zero (coeff_natDegree_ne_zero hf hn)), hn]

/-- **首项系数分解**：非零且次数为 `n` 的 `deg < d` 多项式 ↔
首一 `n` 次多项式 × 非零常数（`r ↦ (C (lc r)⁻¹ r, lc r)`）。 -/
noncomputable def monicScaleEquiv (hn : n < d) :
    {r : Polynomial.degreeLT F d // r.1 ≠ 0 ∧ r.1.natDegree = n} ≃
      {f : F[X] // f.Monic ∧ f.natDegree = n} × {c : F // c ≠ 0} where
  toFun r :=
    (⟨Polynomial.C (r.1.1.coeff n)⁻¹ * r.1.1,
      monic_C_inv_coeff_mul r.2.1 r.2.2,
      natDegree_C_inv_coeff_mul r.2.1 r.2.2⟩,
     ⟨r.1.1.coeff n, coeff_natDegree_ne_zero r.2.1 r.2.2⟩)
  invFun q :=
    ⟨⟨Polynomial.C q.2.1 * q.1.1, Polynomial.mem_degreeLT.mpr (by
        rw [Polynomial.degree_eq_natDegree
          (mul_ne_zero (Polynomial.C_ne_zero.mpr q.2.2) q.1.2.1.ne_zero),
          Polynomial.natDegree_C_mul q.2.2, q.1.2.2]
        exact_mod_cast hn)⟩,
      mul_ne_zero (Polynomial.C_ne_zero.mpr q.2.2) q.1.2.1.ne_zero,
      by rw [Polynomial.natDegree_C_mul q.2.2, q.1.2.2]⟩
  left_inv r := by
    have hc : r.1.1.coeff n ≠ 0 := coeff_natDegree_ne_zero r.2.1 r.2.2
    apply Subtype.ext
    apply Subtype.ext
    change Polynomial.C (r.1.1.coeff n) * (Polynomial.C (r.1.1.coeff n)⁻¹ * r.1.1) = r.1.1
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, one_mul]
  right_inv q := by
    obtain ⟨⟨f, hfm, hfd⟩, ⟨c, hc⟩⟩ := q
    have hfc : f.coeff n = 1 := by
      rw [← hfd, Polynomial.coeff_natDegree, hfm.leadingCoeff]
    have htop : (Polynomial.C c * f).coeff n = c := by
      rw [Polynomial.coeff_C_mul, hfc, mul_one]
    apply Prod.ext
    · apply Subtype.ext
      change Polynomial.C ((Polynomial.C c * f).coeff n)⁻¹ * (Polynomial.C c * f) = f
      rw [htop, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, one_mul]
    · apply Subtype.ext
      change (Polynomial.C c * f).coeff n = c
      exact htop

end MonicScale

/-! ## 结式的缩放 -/

/-- `res(C c · r, D) = c ^ (deg D) · res(r, D)`。 -/
theorem resultant_C_mul_eq_pow {D : F[X]} {d : ℕ} (hd : D.natDegree = d) {c : F} (hc : c ≠ 0)
    (g : F[X]) :
    Polynomial.resultant (Polynomial.C c * g) D
      = c ^ d * Polynomial.resultant g D := by
  have hdeg : (Polynomial.C c * g).natDegree = g.natDegree := Polynomial.natDegree_C_mul hc
  rw [hdeg, hd]
  exact Polynomial.resultant_C_mul_left (f := g) (g := D) (r := c) (m := g.natDegree) (n := d)

/-! ## 主恒等式 -/

/-- 首一 `n` 次多项式的 `η(res(·,D))` 求和就是 `A_n`。 -/
theorem sum_monic_etaQ_resultant (D : F[X]) (n : ℕ) :
    (∑ f : {f : F[X] // f.Monic ∧ f.natDegree = n},
        etaQ (F := F) (Polynomial.resultant f.1 D))
      = AQ (chiResC D) n := by
  rw [AQ_chiResC_eq]
  rfl

/-- **`T` 的分解**：`Σ_{deg r < d} η(res(r, D)) = (Σ_{c ≠ 0} η(c)^d) · Σ_{n<d} A_n`。 -/
theorem sum_degreeLT_resultant_eq {p : ℕ} [Fact p.Prime] [CharP F p]
    {D : F[X]} {d : ℕ} (hd : D.natDegree = d) (hd0 : 0 < d) :
    (∑ r : Polynomial.degreeLT F d, etaQ (F := F) (Polynomial.resultant r.1 D))
      = (∑ c : {c : F // c ≠ 0}, etaQ (F := F) c.1 ^ d)
        * (∑ n ∈ Finset.range d, AQ (chiResC D) n) := by
  classical
  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd0)
  -- `r = 0` 的项为 `0`
  have hzero :
      etaQ (F := F) (Polynomial.resultant ((0 : Polynomial.degreeLT F d) : F[X]) D) = 0 := by
    have h0 : Polynomial.resultant (0 : F[X]) D = 0 := by
      rw [Polynomial.resultant_zero_left, show D.natDegree = d' + 1 from by rw [hd, hd']]
      simp
    change etaQ (F := F) (Polynomial.resultant (0 : F[X]) D) = 0
    rw [h0, etaQ_zero]
  -- 去掉零元后按 `natDegree` 分纤维
  rw [← Finset.sum_erase (s := (Finset.univ : Finset (Polynomial.degreeLT F d)))
    (f := fun r => etaQ (F := F) (Polynomial.resultant r.1 D)) (a := 0) hzero]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Polynomial.degreeLT F d)).erase 0)
    (t := Finset.range d) (g := fun r : Polynomial.degreeLT F d => r.1.natDegree)
    (f := fun r => etaQ (F := F) (Polynomial.resultant r.1 D)) ?hmaps]
  case hmaps =>
    intro r hr
    rw [Finset.mem_range]
    rcases eq_or_ne r.1 0 with h | h
    · rw [h, Polynomial.natDegree_zero]
      omega
    · exact (Polynomial.natDegree_lt_iff_degree_lt h).mpr (Polynomial.mem_degreeLT.mp r.2)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn'
  rw [Finset.mem_range] at hn'
  -- 纤维 = `{r // r ≠ 0 ∧ natDegree r = n}`
  rw [Finset.sum_subtype
    (s := ((Finset.univ : Finset (Polynomial.degreeLT F d)).erase 0).filter
      (fun r => r.1.natDegree = n))
    (p := fun r : Polynomial.degreeLT F d => r.1 ≠ 0 ∧ r.1.natDegree = n)
    (f := fun r => etaQ (F := F) (Polynomial.resultant r.1 D))
    (fun r => by simp [Finset.mem_filter, Finset.mem_erase])]
  -- 用首项系数分解重排
  rw [Fintype.sum_equiv (monicScaleEquiv (F := F) (n := n) (d := d) hn')
    (fun r : {r : Polynomial.degreeLT F d // r.1 ≠ 0 ∧ r.1.natDegree = n} =>
      etaQ (F := F) (Polynomial.resultant r.1.1 D))
    (fun q : {f : F[X] // f.Monic ∧ f.natDegree = n} × {c : F // c ≠ 0} =>
      etaQ (F := F) q.2.1 ^ d * etaQ (F := F) (Polynomial.resultant q.1.1 D))]
  · -- 相加
    rw [Fintype.sum_prod_type]
    calc (∑ f : {f : F[X] // f.Monic ∧ f.natDegree = n},
            ∑ c : {c : F // c ≠ 0},
              etaQ (F := F) c.1 ^ d * etaQ (F := F) (Polynomial.resultant f.1 D))
        = ∑ c : {c : F // c ≠ 0},
            ∑ f : {f : F[X] // f.Monic ∧ f.natDegree = n},
              etaQ (F := F) c.1 ^ d * etaQ (F := F) (Polynomial.resultant f.1 D) :=
          Finset.sum_comm
      _ = ∑ c : {c : F // c ≠ 0},
            etaQ (F := F) c.1 ^ d
              * (∑ f : {f : F[X] // f.Monic ∧ f.natDegree = n},
                  etaQ (F := F) (Polynomial.resultant f.1 D)) := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Finset.mul_sum]
      _ = (∑ c : {c : F // c ≠ 0}, etaQ (F := F) c.1 ^ d)
            * (∑ f : {f : F[X] // f.Monic ∧ f.natDegree = n},
                etaQ (F := F) (Polynomial.resultant f.1 D)) := by
          rw [Finset.sum_mul]
      _ = (∑ c : {c : F // c ≠ 0}, etaQ (F := F) c.1 ^ d) * AQ (chiResC D) n := by
          rw [sum_monic_etaQ_resultant]
  · -- 逐项缩放
    intro r
    have hne : r.1.1 ≠ 0 := r.2.1
    have hdeg : r.1.1.natDegree = n := r.2.2
    have hc : r.1.1.coeff n ≠ 0 := coeff_natDegree_ne_zero hne hdeg
    have hsplit : r.1.1
        = Polynomial.C (r.1.1.coeff n) * (Polynomial.C (r.1.1.coeff n)⁻¹ * r.1.1) := by
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, one_mul]
    show etaQ (F := F) (Polynomial.resultant r.1.1 D)
      = etaQ (F := F) (r.1.1.coeff n) ^ d
        * etaQ (F := F) (Polynomial.resultant (Polynomial.C (r.1.1.coeff n)⁻¹ * r.1.1) D)
    conv_lhs => rw [hsplit]
    rw [resultant_C_mul_eq_pow hd hc, etaQ_mul, etaQ_pow]

/-- 把非零常数上的求和写成 `univ.erase 0`。 -/
theorem sum_subtype_ne_zero_eq_erase (f : F → ℂ) :
    (∑ c : {c : F // c ≠ 0}, f c.1) = ∑ c ∈ (Finset.univ : Finset F).erase 0, f c := by
  exact (Finset.sum_subtype (s := (Finset.univ : Finset F).erase 0) (p := fun c : F => c ≠ 0)
    (f := f) (fun c => by simp)).symm

/-- **`T` 的分解（`univ.erase 0` 形式）**。 -/
theorem sum_degreeLT_resultant_eq' {p : ℕ} [Fact p.Prime] [CharP F p]
    {D : F[X]} {d : ℕ} (hd : D.natDegree = d) (hd0 : 0 < d) :
    (∑ r : Polynomial.degreeLT F d, etaQ (F := F) (Polynomial.resultant r.1 D))
      = (∑ c ∈ (Finset.univ : Finset F).erase 0, etaQ (F := F) c ^ d)
        * (∑ n ∈ Finset.range d, AQ (chiResC D) n) := by
  rw [← sum_subtype_ne_zero_eq_erase (F := F) (fun c => etaQ (F := F) c ^ d)]
  exact sum_degreeLT_resultant_eq hd hd0

/-- **偶数次模**：`T = (q − 1)·L(1)`。 -/
theorem sum_degreeLT_resultant_eq_even {p : ℕ} [Fact p.Prime] [CharP F p]
    {D : F[X]} {d : ℕ} (hp2 : p ≠ 2) (hd : D.natDegree = d) (hd0 : 0 < d) (hev : Even d) :
    (∑ r : Polynomial.degreeLT F d, etaQ (F := F) (Polynomial.resultant r.1 D))
      = ((Fintype.card F : ℂ) - 1) * (∑ n ∈ Finset.range d, AQ (chiResC D) n) := by
  rw [sum_degreeLT_resultant_eq' hd hd0, sum_etaQ_pow d hd0 (by rw [ringChar.eq F p]; exact hp2),
    if_pos hev]

end FormalDerivativeRiemann
