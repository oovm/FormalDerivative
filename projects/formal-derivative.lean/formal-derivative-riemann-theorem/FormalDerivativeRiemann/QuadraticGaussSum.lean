import FormalDerivativeRiemann.GeneralCubicL
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Complex.Basic

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 二次 Gauss 和 `G(t) = Σ_x η(x)ψ(tx)`

设 `F` 是奇特征有限域，`η = quadraticChar F`，`ψ ≠ 1` 是非平凡加性特征
`F → ℂ`。定义

`qGauss ψ t = Σ_{x∈F} η(x) ψ(t x)`。

## 主结果

* `qGauss_zero`：`G(0) = 0`；
* `qGauss_eq_eta_mul`：`t ≠ 0 ⇒ G(t) = η(t)G(1)`；
* `qGauss_sq`：**`G(1)² = η(−1)·q`**。

最后一条是块 B（首项系数 `A_{2g} = q^g`）的核心输入：它把超平面特征和的
Gauss 和平方消去。证明是标准的“乘性代换 + 平移求和”：把 `G(1)²` 写成
`Σ_{x,y} η(x)η(y)ψ(x+y)`，代换 `y = xt` 后对 `x ≠ 0` 求和，
`t = −1` 项贡献 `η(−1)(q−1)`，其余每项贡献 `−η(t)`，再用 `Σ_{t≠0} η(t) = 0`。
-/

namespace FormalDerivativeRiemann

open Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- 复值二次特征 `η(x) = (quadraticChar F x : ℂ)`。 -/
noncomputable def etaQ (x : F) : ℂ := ((quadraticChar F) x : ℂ)

theorem etaQ_zero : etaQ (F := F) 0 = 0 := by
  simp [etaQ]

theorem etaQ_mul (a b : F) : etaQ (F := F) (a * b) = etaQ a * etaQ b := by
  have h : (quadraticChar F) (a * b) = (quadraticChar F) a * (quadraticChar F) b :=
    (quadraticChar F).map_mul a b
  simp only [etaQ, h]
  push_cast
  ring

theorem etaQ_sq {x : F} (hx : x ≠ 0) : etaQ (F := F) x * etaQ x = 1 := by
  have h := quadraticChar_sq_one hx
  have h' : ((quadraticChar F) x : ℂ) ^ 2 = 1 := by
    rw [← Int.cast_pow, h]
    norm_num
  simpa [etaQ, sq] using h'

/-- `η(t⁻¹) = η(t)`（`t ≠ 0`）。 -/
theorem quadraticChar_inv (t : F) : (quadraticChar F) t⁻¹ = (quadraticChar F) t := by
  by_cases ht : t = 0
  · subst ht
    simp
  · have hmul : (quadraticChar F) (t * t⁻¹) = (quadraticChar F) t * (quadraticChar F) t⁻¹ :=
      (quadraticChar F).map_mul t t⁻¹
    have h1 : (quadraticChar F) t * (quadraticChar F) t⁻¹ = 1 := by
      rw [← hmul, mul_inv_cancel₀ ht, MulChar.map_one]
    have h2 : (quadraticChar F) t * (quadraticChar F) t = 1 := by
      have h := quadraticChar_sq_one ht
      rwa [sq] at h
    calc (quadraticChar F) t⁻¹ = 1 * (quadraticChar F) t⁻¹ := (one_mul _).symm
      _ = ((quadraticChar F) t * (quadraticChar F) t) * (quadraticChar F) t⁻¹ := by rw [h2]
      _ = (quadraticChar F) t * ((quadraticChar F) t * (quadraticChar F) t⁻¹) := by ring
      _ = (quadraticChar F) t := by rw [h1, mul_one]

/-- `Σ_{x∈F} η(x) = 0`（复值版）。 -/
theorem sum_etaQ_eq_zero (hk : ringChar F ≠ 2) : (∑ x : F, etaQ x) = 0 := by
  have h0 := quadraticChar_sum_zero (F := F) hk
  have h1 : ((∑ v : F, quadraticChar F v : ℤ) : ℂ) = 0 := by rw [h0]; norm_num
  have h2 : ((∑ v : F, quadraticChar F v : ℤ) : ℂ) = ∑ v : F, etaQ v := by
    rw [Int.cast_sum]
    rfl
  rw [h2] at h1
  exact h1

/-- 去掉 `x = 0` 后的同一和仍为 `0`。 -/
theorem sum_etaQ_erase_zero (hk : ringChar F ≠ 2) :
    (∑ x ∈ (Finset.univ : Finset F).erase 0, etaQ x) = 0 := by
  rw [Finset.sum_erase (s := (Finset.univ : Finset F)) (f := etaQ) (a := 0) etaQ_zero]
  exact sum_etaQ_eq_zero hk

/-! ## 定义与基本性质 -/

/-- 二次 Gauss 和 `G(t) = Σ_x η(x)ψ(tx)`。 -/
noncomputable def qGauss (ψ : AddChar F ℂ) (t : F) : ℂ :=
  ∑ x : F, etaQ x * ψ (t * x)

theorem qGauss_zero (ψ : AddChar F ℂ) (hk : ringChar F ≠ 2) : qGauss ψ 0 = 0 := by
  have h : (∑ x : F, etaQ x * ψ ((0 : F) * x)) = ∑ x : F, etaQ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [zero_mul, AddChar.map_zero_eq_one, mul_one]
  rw [qGauss, h]
  exact sum_etaQ_eq_zero hk

/-- **乘性代换**：`t ≠ 0 ⇒ G(t) = η(t)G(1)`。 -/
theorem qGauss_eq_eta_mul (ψ : AddChar F ℂ) {t : F} (ht : t ≠ 0) :
    qGauss ψ t = etaQ t * qGauss ψ 1 := by
  have hbij : Function.Bijective (fun y : F => t⁻¹ * y) := by
    refine ⟨fun a b h => ?_, fun x => ⟨t * x, ?_⟩⟩
    · simpa using mul_left_cancel₀ (inv_ne_zero ht) h
    · show t⁻¹ * (t * x) = x
      rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  rw [qGauss, qGauss, Finset.mul_sum]
  refine (Fintype.sum_bijective (fun y : F => t⁻¹ * y) hbij
    (fun y : F => etaQ t * (etaQ y * ψ ((1 : F) * y)))
    (fun x : F => etaQ x * ψ (t * x)) ?_).symm
  intro y
  rw [one_mul]
  rw [show t * (t⁻¹ * y) = y from by rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]]
  rw [show etaQ (t⁻¹ * y) = etaQ t⁻¹ * etaQ y from etaQ_mul _ _]
  rw [show etaQ (F := F) t⁻¹ = etaQ t from by
    simp only [etaQ]
    rw [quadraticChar_inv]]
  ring

/-! ## Gauss 和平方 `G(1)² = η(−1)q` -/

/-- 平移求和：`a ≠ 0` 时 `Σ_{x≠0} ψ(ax) = −1`。 -/
theorem sum_psi_erase_zero {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a : F} (ha : a ≠ 0) :
    (∑ x ∈ (Finset.univ : Finset F).erase 0, ψ (a * x)) = -1 := by
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have hchar : ψ.mulShift a ≠ 1 := hprim ha
  have hz : (∑ x : F, ψ (a * x)) = 0 := by
    have h := AddChar.sum_eq_zero_of_ne_one (ψ := ψ.mulShift a) hchar
    simpa only [AddChar.mulShift_apply] using h
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset F) (fun x => ψ (a * x))
    (Finset.mem_univ 0)
  rw [mul_zero, AddChar.map_zero_eq_one, hz] at hsplit
  linear_combination hsplit

/-- **Gauss 和平方**：`G(1)² = η(−1)·#F`。 -/
theorem qGauss_sq (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (hk : ringChar F ≠ 2) :
    qGauss ψ 1 ^ 2 = etaQ (F := F) (-1) * (Fintype.card F : ℂ) := by
  classical
  -- 展开平方
  have hsq : qGauss ψ 1 ^ 2
      = ∑ x : F, ∑ y : F, etaQ x * etaQ y * ψ (x + y) := by
    rw [qGauss, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [one_mul, one_mul, AddChar.map_add_eq_mul]
    ring
  -- 去掉为零的项
  have hdropx : ∀ x : F, x ∉ (Finset.univ : Finset F).erase 0 →
      (∑ y : F, etaQ x * etaQ y * ψ (x + y)) = 0 := by
    intro x hx
    have hx0 : x = 0 := by
      by_contra h
      exact hx (Finset.mem_erase.mpr ⟨h, Finset.mem_univ x⟩)
    rw [hx0]
    simp [etaQ_zero]
  have hdropy : ∀ x : F, ∀ y : F, y ∉ (Finset.univ : Finset F).erase 0 →
      etaQ x * etaQ y * ψ (x + y) = 0 := by
    intro x y hy
    have hy0 : y = 0 := by
      by_contra h
      exact hy (Finset.mem_erase.mpr ⟨h, Finset.mem_univ y⟩)
    rw [hy0, etaQ_zero, mul_zero, zero_mul]
  have hdrop : (∑ x : F, ∑ y : F, etaQ x * etaQ y * ψ (x + y))
      = ∑ x ∈ (Finset.univ : Finset F).erase 0,
          ∑ y ∈ (Finset.univ : Finset F).erase 0, etaQ x * etaQ y * ψ (x + y) := by
    rw [← Finset.sum_subset (Finset.erase_subset (0 : F) Finset.univ)
      (fun x _ hx => hdropx x hx)]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (Finset.sum_subset (Finset.erase_subset (0 : F) Finset.univ)
      (fun y _ hy => hdropy x y hy)).symm
  -- 内层代换 `y = x·t`
  have hsub : ∀ x ∈ (Finset.univ : Finset F).erase 0,
      (∑ y ∈ (Finset.univ : Finset F).erase 0, etaQ x * etaQ y * ψ (x + y))
        = ∑ t ∈ (Finset.univ : Finset F).erase 0, etaQ t * ψ (x * (1 + t)) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have himg : Finset.image (fun t : F => x * t) ((Finset.univ : Finset F).erase 0)
        = (Finset.univ : Finset F).erase 0 := by
      ext y
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact mul_ne_zero hx0 ht
      · intro hy
        exact ⟨x⁻¹ * y, mul_ne_zero (inv_ne_zero hx0) hy, by
          show x * (x⁻¹ * y) = y
          rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]⟩
    conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ hx0 h)]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    rw [etaQ_mul x t]
    rw [show x + x * t = x * (1 + t) from by ring]
    have hsq' : etaQ x * etaQ x = 1 := etaQ_sq hx0
    linear_combination (etaQ t * ψ (x * (1 + t))) * hsq'
  -- 交换求和次序
  have hswap : (∑ x ∈ (Finset.univ : Finset F).erase 0,
        ∑ t ∈ (Finset.univ : Finset F).erase 0, etaQ t * ψ (x * (1 + t)))
      = ∑ t ∈ (Finset.univ : Finset F).erase 0,
          etaQ t * (∑ x ∈ (Finset.univ : Finset F).erase 0, ψ (x * (1 + t))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
  -- 固定 `t` 的内层和
  have hinner : ∀ t ∈ (Finset.univ : Finset F).erase 0,
      (∑ x ∈ (Finset.univ : Finset F).erase 0, ψ (x * (1 + t)))
        = if t = -1 then (Fintype.card F : ℂ) - 1 else -1 := by
    intro t ht
    by_cases ht1 : t = -1
    · rw [if_pos ht1, ht1]
      have hconst : ∀ x : F, ψ (x * (1 + (-1 : F))) = 1 := by
        intro x
        rw [add_neg_cancel, mul_zero, AddChar.map_zero_eq_one]
      simp only [hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
        Finset.card_univ, nsmul_eq_mul, mul_one]
      have hc1 : 1 ≤ Fintype.card F := Fintype.card_pos
      rw [Nat.cast_sub hc1]
      ring
    · rw [if_neg ht1]
      have h1t : (1 + t) ≠ 0 := by
        intro h
        exact ht1 (by linear_combination h)
      have hstep : (∑ x ∈ (Finset.univ : Finset F).erase 0, ψ (x * (1 + t)))
          = ∑ x ∈ (Finset.univ : Finset F).erase 0, ψ ((1 + t) * x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_comm]
      rw [hstep]
      exact sum_psi_erase_zero hψ h1t
  -- 收尾：`η(−1)(q−1) + Σ_{t≠0,t≠−1} η(t)·(−1) = η(−1)q`
  have hneg : (-1 : F) ∈ (Finset.univ : Finset F).erase 0 := by
    rw [Finset.mem_erase]
    exact ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩
  have hsum0 : (∑ t ∈ (Finset.univ : Finset F).erase 0, etaQ t) = 0 :=
    sum_etaQ_erase_zero hk
  have hfin : (∑ t ∈ (Finset.univ : Finset F).erase 0,
        etaQ t * (if t = -1 then (Fintype.card F : ℂ) - 1 else -1))
      = etaQ (F := F) (-1) * (Fintype.card F : ℂ) := by
    rw [← Finset.add_sum_erase ((Finset.univ : Finset F).erase 0)
      (fun t => etaQ t * (if t = -1 then (Fintype.card F : ℂ) - 1 else -1)) hneg]
    rw [if_pos rfl]
    have hstep : ∀ t ∈ ((Finset.univ : Finset F).erase 0).erase (-1),
        etaQ t * (if t = -1 then (Fintype.card F : ℂ) - 1 else -1) = -etaQ t := by
      intro t ht
      have ht1 : t ≠ -1 := (Finset.mem_erase.mp ht).1
      rw [if_neg ht1]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_neg_distrib]
    have hsplit := Finset.sum_erase_eq_sub (s := (Finset.univ : Finset F).erase 0)
      (f := etaQ) hneg
    rw [hsplit, hsum0]
    ring
  calc qGauss ψ 1 ^ 2
      = ∑ x : F, ∑ y : F, etaQ x * etaQ y * ψ (x + y) := hsq
    _ = ∑ x ∈ (Finset.univ : Finset F).erase 0,
          ∑ y ∈ (Finset.univ : Finset F).erase 0, etaQ x * etaQ y * ψ (x + y) := hdrop
    _ = ∑ x ∈ (Finset.univ : Finset F).erase 0,
          ∑ t ∈ (Finset.univ : Finset F).erase 0, etaQ t * ψ (x * (1 + t)) :=
        Finset.sum_congr rfl hsub
    _ = ∑ t ∈ (Finset.univ : Finset F).erase 0,
          etaQ t * (∑ x ∈ (Finset.univ : Finset F).erase 0, ψ (x * (1 + t))) := hswap
    _ = ∑ t ∈ (Finset.univ : Finset F).erase 0,
          etaQ t * (if t = -1 then (Fintype.card F : ℂ) - 1 else -1) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hinner t ht]
    _ = etaQ (F := F) (-1) * (Fintype.card F : ℂ) := hfin

end FormalDerivativeRiemann
