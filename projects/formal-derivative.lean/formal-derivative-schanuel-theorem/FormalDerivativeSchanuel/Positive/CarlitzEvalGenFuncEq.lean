import FormalDerivativeSchanuel.Positive.CarlitzEvalGen

/-!
# 一般素数幂 `q = p^f` 的 Carlitz 指数函数方程（25 号 · 「验收按所有 q」）

在 `k∞ = F((u))`（`F` 有限域，`p = char F`，`q = #F = p^f`）上证明

`e_C(θz) = θ·e_C(z) + e_C(z)^q`。

关键新工具是 `p^f` 次幂的 `tsum` 公式：`(Σ' g)^(p^f) = Σ' g^(p^f)`，
它依赖 `q` 为素幂时 `x ↦ x^q` 的加性（`add_pow_char_pow`，即 Frobenius 的 `f` 次迭代）。
`q = 2` 的专用版本见 `Positive.CarlitzEvalFuncEq`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-- `k∞ = F((u))` 的示性数为 `p = char F`。 -/
instance : CharP (LaurentSeries F) p :=
  charP_of_injective_ringHom (f := (HahnSeries.C : F →+* LaurentSeries F))
    HahnSeries.C_injective p

/-! ## `p^f` 次幂的 `tsum` 公式 -/

/-- **`p^f` 次幂保持可和性**：`g` 可和 ⇒ `g^(p^f)` 可和。 -/
theorem summable_pow_prime_pow (g : ℕ → LaurentSeries F) (hg : Summable g) (e : ℕ) :
    Summable (fun n => (g n) ^ (p ^ e)) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero] at hg ⊢
  have hcont : Tendsto (fun x : LaurentSeries F => x ^ (p ^ e)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x : LaurentSeries F => x ^ (p ^ e)) := continuous_pow _
    have := hc.tendsto (0 : LaurentSeries F)
    rwa [zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)] at this
  exact hcont.comp hg

/-- **`p^f` 次幂的 `tsum` 公式**：`(Σ' g)^(p^f) = Σ' g^(p^f)`。

部分和用 `add_pow_char_pow`（Frobenius 加性），两边取极限、极限唯一。 -/
theorem tsum_pow_prime_pow (g : ℕ → LaurentSeries F) (hg : Summable g) (e : ℕ) :
    (∑' n, g n) ^ (p ^ e) = ∑' n, (g n) ^ (p ^ e) := by
  have hgq : Summable (fun n => (g n) ^ (p ^ e)) :=
    summable_pow_prime_pow (F := F) (p := p) (g := g) (hg := hg) (e := e)
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, g n) ^ (p ^ e)
        = ∑ n ∈ Finset.range N, (g n) ^ (p ^ e) := by
    intro N
    induction N with
    | zero =>
        rw [Finset.sum_range_zero, Finset.sum_range_zero,
          zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)]
    | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, add_pow_char_pow, ih]
  have h1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (g n) ^ (p ^ e)) atTop
      (𝓝 (∑' n, (g n) ^ (p ^ e))) := hgq.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, g n) ^ (p ^ e)) atTop
      (𝓝 ((∑' n, g n) ^ (p ^ e))) := hg.hasSum.tendsto_sum_nat.pow (p ^ e)
  rw [show (fun N : ℕ => (∑ n ∈ Finset.range N, g n) ^ (p ^ e))
      = fun N : ℕ => ∑ n ∈ Finset.range N, (g n) ^ (p ^ e) from funext hpartial] at h2
  exact tendsto_nhds_unique h2 h1

/-! ## 分母的 `q`-递推与逐项恒等式 -/

/-- `θ^{q^m} ≠ θ`（`m ≥ 1`）。 -/
theorem thetaG_pow_ne (m : ℕ) (hm : 1 ≤ m) :
    (thetaG F) ^ (Fintype.card F ^ m) ≠ thetaG F := by
  intro h
  have hv := v_thetaG_pow_sub_theta F m hm
  rw [h, sub_self, map_zero] at hv
  exact WithZero.exp_ne_zero (a := ((Fintype.card F ^ m : ℕ) : ℤ)) hv.symm

/-- **逐项恒等式**：`D_{n+1}⁻¹·θ^{q^{n+1}} = θ·D_{n+1}⁻¹ + (D_n⁻¹)^q`。 -/
theorem inv_carlitzDGen_succ_mul_theta_pow (n : ℕ) :
    (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n + 1))⁻¹
        * (thetaG F) ^ (Fintype.card F ^ (n + 1))
      = thetaG F * (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n + 1))⁻¹
        + ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹) ^ (Fintype.card F) := by
  set D := CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n + 1) with hDdef
  set E := CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n with hEdef
  have hD : D ≠ 0 :=
    CarlitzGen.carlitzDGen_ne_zero (Fintype.card F) (thetaG F)
      (fun m hm => thetaG_pow_ne F m hm) (n + 1)
  have hE : E ≠ 0 :=
    CarlitzGen.carlitzDGen_ne_zero (Fintype.card F) (thetaG F)
      (fun m hm => thetaG_pow_ne F m hm) n
  have hrec : D = ((thetaG F) ^ (Fintype.card F ^ (n + 1)) - thetaG F) * E ^ (Fintype.card F) :=
    CarlitzGen.carlitzDGen_succ (Fintype.card F) (thetaG F) n
  refine mul_left_cancel₀ hD ?_
  rw [mul_add]
  have hL : D * (D⁻¹ * (thetaG F) ^ (Fintype.card F ^ (n + 1)))
      = (thetaG F) ^ (Fintype.card F ^ (n + 1)) := by
    rw [← mul_assoc, mul_inv_cancel₀ hD, one_mul]
  have hR1 : D * (thetaG F * D⁻¹) = thetaG F := by
    rw [mul_comm (thetaG F) D⁻¹, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]
  have hR2 : D * ((E⁻¹) ^ (Fintype.card F))
      = (thetaG F) ^ (Fintype.card F ^ (n + 1)) - thetaG F := by
    rw [hrec]
    calc ((thetaG F) ^ (Fintype.card F ^ (n + 1)) - thetaG F) * E ^ (Fintype.card F)
          * (E⁻¹) ^ (Fintype.card F)
        = ((thetaG F) ^ (Fintype.card F ^ (n + 1)) - thetaG F)
            * (E ^ (Fintype.card F) * (E⁻¹) ^ (Fintype.card F)) := by ring
      _ = ((thetaG F) ^ (Fintype.card F ^ (n + 1)) - thetaG F) * 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hE, one_pow]
      _ = (thetaG F) ^ (Fintype.card F ^ (n + 1)) - thetaG F := mul_one _
  rw [hL, hR1, hR2]
  ring

/-! ## 函数方程 -/

/-- **Carlitz 指数函数方程**（一般素数幂 `q = p^f`）：`e_C(θz) = θ·e_C(z) + e_C(z)^q`。 -/
theorem expCarlitzEvalG_thetaG_mul (hcard : Fintype.card F = p ^ f)
    (z : LaurentSeries F) :
    expCarlitzEvalG F (thetaG F * z)
      = thetaG F * expCarlitzEvalG F z + (expCarlitzEvalG F z) ^ (Fintype.card F) := by
  -- 零次项拆分
  have hsplit1 : expCarlitzEvalG F (thetaG F * z)
      = thetaG F * z
        + ∑' n : ℕ, (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n + 1))⁻¹
            * (thetaG F * z) ^ (Fintype.card F ^ (n + 1)) := by
    unfold expCarlitzEvalG
    rw [(summable_expCarlitzEvalG F (thetaG F * z)).tsum_eq_zero_add]
    simp [CarlitzGen.carlitzDGen_zero]
  have hsplit2 : expCarlitzEvalG F z
      = z + ∑' n : ℕ, (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n + 1))⁻¹
          * z ^ (Fintype.card F ^ (n + 1)) := by
    unfold expCarlitzEvalG
    rw [(summable_expCarlitzEvalG F z).tsum_eq_zero_add]
    simp [CarlitzGen.carlitzDGen_zero]
  have hsplit3 : (expCarlitzEvalG F z) ^ (Fintype.card F)
      = ∑' n : ℕ, ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
          * z ^ (Fintype.card F ^ n)) ^ (Fintype.card F) := by
    unfold expCarlitzEvalG
    rw [show Fintype.card F = p ^ f from hcard]
    have hsum : Summable (fun n : ℕ => (CarlitzGen.carlitzDGen (p ^ f) (thetaG F) n)⁻¹
        * z ^ ((p ^ f) ^ n)) := by
      simpa [hcard] using summable_expCarlitzEvalG F z
    exact tsum_pow_prime_pow (F := F) (p := p) (e := f)
      (g := fun n : ℕ => (CarlitzGen.carlitzDGen (p ^ f) (thetaG F) n)⁻¹
        * z ^ ((p ^ f) ^ n)) hsum
  -- 可和性
  have htail : Summable (fun n : ℕ =>
      (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n + 1))⁻¹
        * z ^ (Fintype.card F ^ (n + 1))) :=
    (summable_nat_add_iff 1).mpr (summable_expCarlitzEvalG F z)
  have hG : Summable (fun n : ℕ =>
      thetaG F * ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n + 1))⁻¹
        * z ^ (Fintype.card F ^ (n + 1)))) :=
    htail.mul_left (thetaG F)
  have hH : Summable (fun n : ℕ =>
      ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
        * z ^ (Fintype.card F ^ n)) ^ (Fintype.card F)) := by
    have h := summable_pow_prime_pow (F := F) (p := p) (e := f)
      (g := fun n : ℕ => (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
        * z ^ (Fintype.card F ^ n))
      (summable_expCarlitzEvalG F z)
    simpa [hcard] using h
  -- 逐项恒等式（乘上 `z^{q^{n+1}}`）
  have hterm : ∀ n : ℕ,
      (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n + 1))⁻¹
          * (thetaG F * z) ^ (Fintype.card F ^ (n + 1))
        = thetaG F * ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n + 1))⁻¹
            * z ^ (Fintype.card F ^ (n + 1)))
          + ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
            * z ^ (Fintype.card F ^ n)) ^ (Fintype.card F) := by
    intro n
    rw [mul_pow, ← mul_assoc, inv_carlitzDGen_succ_mul_theta_pow F n, add_mul, mul_pow,
      ← pow_mul]
    congr 1
    ring
  -- 主计算
  calc expCarlitzEvalG F (thetaG F * z)
      = thetaG F * z + ∑' n : ℕ,
          (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n + 1))⁻¹
            * (thetaG F * z) ^ (Fintype.card F ^ (n + 1)) := hsplit1
    _ = thetaG F * z + ∑' n : ℕ,
          (thetaG F * ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n + 1))⁻¹
              * z ^ (Fintype.card F ^ (n + 1)))
            + ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
              * z ^ (Fintype.card F ^ n)) ^ (Fintype.card F)) := by
        rw [tsum_congr hterm]
    _ = thetaG F * z
          + (thetaG F * (∑' n : ℕ,
              (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n + 1))⁻¹
                * z ^ (Fintype.card F ^ (n + 1)))
            + ∑' n : ℕ, ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
              * z ^ (Fintype.card F ^ n)) ^ (Fintype.card F)) := by
        rw [hG.tsum_add hH, tsum_mul_left]
    _ = thetaG F * (z + ∑' n : ℕ,
            (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n + 1))⁻¹
              * z ^ (Fintype.card F ^ (n + 1)))
          + ∑' n : ℕ, ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
              * z ^ (Fintype.card F ^ n)) ^ (Fintype.card F) := by
        ring
    _ = thetaG F * expCarlitzEvalG F z + (expCarlitzEvalG F z) ^ (Fintype.card F) := by
        rw [← hsplit2, ← hsplit3]

/-! ## 加性与核的 `F_p[θ]`-模结构 -/

/-- **`F_p`-线性**：`e_C(z + w) = e_C(z) + e_C(w)`（`x ↦ x^q` 加性）。 -/
theorem expCarlitzEvalG_add (hcard : Fintype.card F = p ^ f)
    (z w : LaurentSeries F) :
    expCarlitzEvalG F (z + w) = expCarlitzEvalG F z + expCarlitzEvalG F w := by
  unfold expCarlitzEvalG
  rw [show (fun n : ℕ =>
        (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
          * (z + w) ^ (Fintype.card F ^ n))
      = (fun n : ℕ =>
          (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
            * z ^ (Fintype.card F ^ n)
          + (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
            * w ^ (Fintype.card F ^ n)) from by
    funext n
    have hq : (Fintype.card F) ^ n = p ^ (f * n) := by
      rw [hcard, ← pow_mul]
    rw [hq, add_pow_char_pow]
    ring]
  exact (summable_expCarlitzEvalG F z).tsum_add (summable_expCarlitzEvalG F w)

/-- **核对加法封闭**：`e_C(z) = e_C(w) = 0 → e_C(z+w) = 0`。 -/
theorem expCarlitzEvalG_add_eq_zero (hcard : Fintype.card F = p ^ f)
    {z w : LaurentSeries F}
    (hz : expCarlitzEvalG F z = 0) (hw : expCarlitzEvalG F w = 0) :
    expCarlitzEvalG F (z + w) = 0 := by
  rw [expCarlitzEvalG_add F p f hcard, hz, hw, add_zero]

/-- **核对 `θ`-乘法封闭**：`e_C(z) = 0 → e_C(θz) = 0`。 -/
theorem expCarlitzEvalG_thetaG_mul_eq_zero (hcard : Fintype.card F = p ^ f)
    {z : LaurentSeries F} (hz : expCarlitzEvalG F z = 0) :
    expCarlitzEvalG F (thetaG F * z) = 0 := by
  have hp0 : p ^ f ≠ 0 := pow_ne_zero f (Fact.out : p.Prime).ne_zero
  rw [expCarlitzEvalG_thetaG_mul F p f hcard, hz, mul_zero, hcard, zero_pow hp0, add_zero]

/-- **核对 `θ^n`-乘法封闭**：`e_C(z) = 0 → e_C(θ^n·z) = 0`。 -/
theorem expCarlitzEvalG_thetaG_pow_mul_eq_zero (hcard : Fintype.card F = p ^ f)
    (n : ℕ) {z : LaurentSeries F} (hz : expCarlitzEvalG F z = 0) :
    expCarlitzEvalG F ((thetaG F) ^ n * z) = 0 := by
  induction n generalizing z with
  | zero => simpa using hz
  | succ n ih =>
      rw [pow_succ, mul_assoc]
      exact ih (expCarlitzEvalG_thetaG_mul_eq_zero F p f hcard hz)

end OmegaGen
end Positive
end FormalDerivativeSchanuel
