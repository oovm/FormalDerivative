import FormalDerivativeRiemann.ArtinSchreierGauss

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

/-!
# 特征二 Artin–Schreier 曲线的点数与 Hasse–Weil 界（逻辑块 F1-d）

对 `C_h : y² + y = x^{2^h+1}`（`F₂` 上、`h ≥ 1`、亏格 `2^{h-1}`），
第 `n` 层 `K = F_{2^n}`（`n ≥ 1`）上的仿射点数满足

  `#C_h(K) = q + S_n`，`S_n = Σ_x (-1)^{Tr(x^{2^h+1})}`，

于是由 Gauss 界（`gauss_sum_bound`）得到

  `|#C_h(K) - q| ≤ 2^h·√q = 2g·√q`（`g = 2^{h-1}`）。

这是曲线 `C_h` 的 Hasse–Weil 界对**每一层扩张**与**每个 `h`** 的统一形式，
等价于该族曲线的函数域 RH（等号一侧另需函数方程/乘积公式，属标准曲线 zeta 输入）。
-/

namespace FormalDerivativeRiemann
namespace ArtinSchreier

open Polynomial Finset
open scoped BigOperators

variable {n : ℕ}

/-- **仿射点数公式**：`#C_h(F_{2^n}) = q + S_n`。 -/
theorem affine_card (hn : n ≠ 0) (h : ℕ) :
    ((Finset.univ.filter (fun p : GaloisField 2 n × GaloisField 2 n =>
        p.2 ^ 2 + p.2 = p.1 ^ (2 ^ h + 1))).card : ℝ)
      = (Fintype.card (GaloisField 2 n) : ℝ)
        + ∑ x : GaloisField 2 n, epsR (Qh h x) := by
  classical
  -- ## 1. 按 `x` 分纤维（子类型等价 + sigma 分解）
  have h1 : (Finset.univ.filter (fun p : GaloisField 2 n × GaloisField 2 n =>
        p.2 ^ 2 + p.2 = p.1 ^ (2 ^ h + 1))).card
      = ∑ x : GaloisField 2 n,
          (Finset.univ.filter (fun y : GaloisField 2 n => y ^ 2 + y = x ^ (2 ^ h + 1))).card := by
    rw [← Fintype.card_subtype (fun p : GaloisField 2 n × GaloisField 2 n =>
      p.2 ^ 2 + p.2 = p.1 ^ (2 ^ h + 1))]
    let e : {p : GaloisField 2 n × GaloisField 2 n //
          p.2 ^ 2 + p.2 = p.1 ^ (2 ^ h + 1)} ≃
        Σ x : GaloisField 2 n, {y : GaloisField 2 n // y ^ 2 + y = x ^ (2 ^ h + 1)} :=
      { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
        invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
        left_inv := fun p => rfl
        right_inv := fun s => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.card_subtype]
  -- ## 2. 每个纤维的基数 = `1 + epsR (Qh h x)`
  have h2 : ∀ x : GaloisField 2 n,
      ((Finset.univ.filter (fun y : GaloisField 2 n =>
        y ^ 2 + y = x ^ (2 ^ h + 1))).card : ℝ) = 1 + epsR (Qh h x) := by
    intro x
    rw [card_fiber_tr2 hn (x ^ (2 ^ h + 1))]
    by_cases hx : tr2 (x ^ (2 ^ h + 1)) = 0
    · rw [if_pos hx]
      have hQ : Qh h x = 0 := hx
      rw [hQ, epsR_zero]
      norm_num
    · rw [if_neg hx]
      have hQ : Qh h x = tr2 (x ^ (2 ^ h + 1)) := rfl
      have hE : epsR (Qh h x) = -1 := by
        rw [hQ, epsR]
        exact if_neg hx
      rw [hE]
      norm_num
  -- ## 3. 求和
  calc ((Finset.univ.filter (fun p : GaloisField 2 n × GaloisField 2 n =>
          p.2 ^ 2 + p.2 = p.1 ^ (2 ^ h + 1))).card : ℝ)
      = ∑ x : GaloisField 2 n,
          ((Finset.univ.filter (fun y : GaloisField 2 n =>
            y ^ 2 + y = x ^ (2 ^ h + 1))).card : ℝ) := by
        rw [h1]; push_cast; rfl
    _ = ∑ x : GaloisField 2 n, (1 + epsR (Qh h x)) :=
        Finset.sum_congr rfl fun x _ => h2 x
    _ = (Fintype.card (GaloisField 2 n) : ℝ)
        + ∑ x : GaloisField 2 n, epsR (Qh h x) := by
        rw [Finset.sum_add_distrib]
        simp

/-- **Hasse–Weil 界（仿射形式）**：`|#C_h(F_{2^n}) - q| ≤ 2^h·√q = 2g·√q`。 -/
theorem hasseWeil_affine (hn : n ≠ 0) (h : ℕ) (hh : 1 ≤ h) :
    |((Finset.univ.filter (fun p : GaloisField 2 n × GaloisField 2 n =>
        p.2 ^ 2 + p.2 = p.1 ^ (2 ^ h + 1))).card : ℝ)
      - (Fintype.card (GaloisField 2 n) : ℝ)|
      ≤ (2 : ℝ) ^ h * Real.sqrt (Fintype.card (GaloisField 2 n)) := by
  rw [affine_card hn h]
  have hsub : (Fintype.card (GaloisField 2 n) : ℝ)
        + (∑ x : GaloisField 2 n, epsR (Qh h x))
        - (Fintype.card (GaloisField 2 n) : ℝ)
      = ∑ x : GaloisField 2 n, epsR (Qh h x) := by ring
  rw [hsub]
  exact gauss_sum_bound hn h hh

/-- **Hasse–Weil 界（亏格形式）**：`|#C_h(F_{2^n}) - q| ≤ 2g·√q`，`g = 2^{h-1}`。 -/
theorem hasseWeil_affine_two_g (hn : n ≠ 0) (h : ℕ) (hh : 1 ≤ h) :
    |((Finset.univ.filter (fun p : GaloisField 2 n × GaloisField 2 n =>
        p.2 ^ 2 + p.2 = p.1 ^ (2 ^ h + 1))).card : ℝ)
      - (Fintype.card (GaloisField 2 n) : ℝ)|
      ≤ 2 * ((2 : ℝ) ^ (h - 1)) * Real.sqrt (Fintype.card (GaloisField 2 n)) := by
  have hmain := hasseWeil_affine hn h hh
  have hpow : (2 : ℝ) ^ h = 2 * (2 : ℝ) ^ (h - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rwa [hpow] at hmain

end ArtinSchreier
end FormalDerivativeRiemann
