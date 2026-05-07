import FormalDerivativeRiemann.KummerSplitLeadGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 分裂任意次数模的首项系数（全部剩余类）（逻辑块 S15）

S6e 的 `norm_AQ_leading_split_cubic` 只覆盖 `d ≡ 1 (mod 3)`（此时 `χ^d = χ`）。
本块补齐其余两个剩余类，覆盖全部 `d ≥ 1`：

* `d ≡ 2 (mod 3)`：`χ^d = χ²`，Gauss 和求值的收尾项是 `G(χ)`，
  `‖A_{d−1}‖ = (√q)^{d−1}`；
* `d ≡ 0 (mod 3)`：`χ^d = 1`，收尾项是 `Σ_{s≠0} ψ(−s) = −1`，
  `‖A_{d−1}‖ = (√q)^{d−2}`（L 因子多一个平凡因子 `1−u`）。

两块的证明结构照搬 S6e：超平面特征和 → 逐坐标 Gauss 和 → 求和 → 取模长。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-! ## 算术准备 -/

/-- 纯算术：`q⁻¹·(√q)^d = (√q)^{d−2}`（`d ≥ 2`）。 -/
theorem inv_mul_pow_sqrt {q : ℝ} (hq : 0 < q) {d : ℕ} (hd : 2 ≤ d) :
    q⁻¹ * Real.sqrt q ^ d = Real.sqrt q ^ (d - 2) := by
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hd' : d = (d - 2) + 2 := (Nat.sub_add_cancel hd).symm
  have hthis : Real.sqrt q ^ d = Real.sqrt q ^ (d - 2) * q := by
    conv_lhs => rw [hd']
    rw [pow_add, hsq]
  rw [hthis]
  field_simp

/-! ## `d ≡ 2 (mod 3)`：`χ^d = χ²` -/

/-- **平方类 Gauss 和求值**：`χ ≠ 1`、`χ³ = 1`、`χ^d = χ²`（逐点）、`c_i ≠ 0` 时
`Σ_s ψ(−s)∏_i Σ_x χ(x)ψ(sc_ix) = χ(∏c)⁻¹·χ(−1)·G(χ)^d·G(χ)`。 -/
theorem sum_psi_gauss_prod_gen_sq {ψ : AddChar k ℂ} (χ : MulChar k ℂ)
    (hχ1 : χ ≠ 1) (hχ3 : χ ^ 3 = 1) {d : ℕ}
    (hχd : ∀ x : k, χ x ^ d = (χ x) ^ 2)
    {c : Fin d → k} (hc : ∀ i, c i ≠ 0) :
    (∑ s : k, ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x))
      = (χ (∏ i, c i))⁻¹ * χ (-1) * (gaussSum χ ψ) ^ d * gaussSum χ ψ := by
  classical
  have hd0 : d ≠ 0 := by
    intro h0
    have h := hχd 0
    rw [h0, pow_zero, MulChar.map_zero, zero_pow (by norm_num : 2 ≠ 0)] at h
    exact one_ne_zero h
  have hz : ∀ s : k, s = 0 → ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x) = 0 := by
    intro s hs
    have hzero : ∏ i, ∑ x : k, χ x * ψ (s * c i * x) = 0 := by
      rw [hs]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hd0⟩) ?_
      simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
      exact MulChar.sum_eq_zero_of_ne_one hχ1
    rw [hzero, mul_zero]
  have hterm : ∀ s : k, s ≠ 0 →
      ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x)
        = ((χ (∏ i, c i))⁻¹ * (gaussSum χ ψ) ^ d) * (ψ (-s) * χ s) := by
    intro s hs
    have hfac : ∀ i : Fin d, (∑ x : k, χ x * ψ (s * c i * x))
        = (χ (s * c i))⁻¹ * gaussSum χ ψ :=
      fun i => sum_mul_psi_eq_inv_mul_gaussSum χ hs (hc i)
    have hprod : (∏ i, ∑ x : k, χ x * ψ (s * c i * x))
        = (∏ i : Fin d, (χ (s * c i))⁻¹) * (gaussSum χ ψ) ^ d := by
      rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcprod : (∏ i : Fin d, c i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)
    have hsq : (χ s)⁻¹ ^ 2 = χ s := by
      have hz3 : χ s ^ 3 = 1 := by
        have h := DFunLike.congr_fun hχ3 s
        rwa [MulChar.pow_apply' χ (by norm_num : (3 : ℕ) ≠ 0) s,
          MulChar.one_apply (isUnit_iff_ne_zero.mpr hs)] at h
      have hz0 : χ s ≠ 0 := PowerFiber.apply_ne_zero hs
      calc (χ s)⁻¹ ^ 2 = (χ s)⁻¹ ^ 2 * 1 := by ring
        _ = (χ s)⁻¹ ^ 2 * (χ s) ^ 3 := by rw [hz3]
        _ = ((χ s)⁻¹ * (χ s)) ^ 2 * (χ s) := by ring
        _ = χ s := by rw [inv_mul_cancel₀ hz0, one_pow, one_mul]
    have hprod2 : (∏ i : Fin d, (χ (s * c i))⁻¹) = (χ (∏ i, c i))⁻¹ * χ s := by
      rw [Finset.prod_inv_distrib, ← mulChar_prod]
      have harg : (∏ i : Fin d, (s * c i)) = s ^ d * ∏ i, c i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [harg, map_mul, map_pow, hχd s, mul_inv_rev]
      congr 1
      rw [pow_two, mul_inv_rev, ← pow_two]
      exact hsq
    rw [hprod, hprod2]
    ring
  rw [← Finset.sum_erase (s := (Finset.univ : Finset k))
    (f := fun s => ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x)) (a := 0) (hz 0 rfl)]
  rw [Finset.sum_congr rfl (fun s hs => hterm s (Finset.mem_erase.mp hs).1)]
  rw [← Finset.mul_sum, sum_psi_neg_mul_char χ]
  ring

/-- **分裂 `d ≡ 2 (mod 3)` 次模的首项系数**：`‖A_{d−1}‖ = (√q)^{d−1}`。 -/
theorem norm_AQ_leading_split_cubic_d2 {φ : MulChar kˣ ℂ} (hφ1 : φ ≠ 1)
    (hφ3 : φ ^ 3 = 1) {d : ℕ} (hd1 : 1 ≤ d) (hdmod : d % 3 = 2)
    {a : Fin d → k} (ha : Function.Injective a) :
    ‖AQ (kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i)))) (d - 1)‖
      = (Real.sqrt (Fintype.card k)) ^ (d - 1) := by
  classical
  set χ : MulChar k ℂ := kummerChar φ with hχ
  have hχ1 : χ ≠ 1 := kummerChar_ne_one hφ1
  have hχ3 : χ ^ 3 = 1 := kummerChar_pow_three hφ3
  have hχd : ∀ x : k, χ x ^ d = (χ x) ^ 2 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, MulChar.map_zero, zero_pow (by omega : d ≠ 0),
        zero_pow (by norm_num : 2 ≠ 0)]
    · have hzd : χ x ^ 3 = 1 := by
        have h := DFunLike.congr_fun hχ3 x
        rwa [MulChar.pow_apply' χ (by norm_num : (3 : ℕ) ≠ 0) x,
          MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)] at h
      have hd' : d = 3 * (d / 3) + 2 := by
        have h := Nat.mod_add_div d 3
        omega
      rw [hd', pow_add, pow_mul, hzd, one_pow, one_mul]
  have hχinv1 : χ⁻¹ ≠ 1 := by
    intro h
    apply hχ1
    have h2 : (χ⁻¹)⁻¹ = (1 : MulChar k ℂ) := by
      rw [h, inv_one]
    rw [← h2]
    apply MulChar.ext'
    intro x
    by_cases hx : x = 0
    · rw [hx]
      simp
    · rw [MulChar.inv_apply', MulChar.inv_apply', inv_inv]
  have hc : ∀ i : Fin d, lagWeight a i ≠ 0 := by
    intro i
    rw [lagWeight]
    refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero_of_ne fun h' => hji (ha h').symm
  have hcprod : (∏ i : Fin d, lagWeight a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)
  obtain ⟨ψ, hψ⟩ := Diagonal.exists_addChar_ne_one (F := k)
  rw [AQ_split_eq_gen hd1 ha,
    sum_hyperplane_prod_mulChar χ ψ hψ (fun i => lagWeight a i),
    sum_psi_gauss_prod_gen_sq χ hχ1 hχ3 hχd hc]
  have hqpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hA : ‖(χ (∏ i, lagWeight a i))⁻¹‖ = 1 := by
    rw [norm_inv, PowerFiber.norm_apply_eq_one hcprod, inv_one]
  have hB : ‖χ (-1 : k)‖ = 1 :=
    PowerFiber.norm_apply_eq_one (by norm_num : (-1 : k) ≠ 0)
  have hG : ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card k) :=
    norm_gaussSum χ hχ1 ψ hψ
  have hq : ‖(1 / (Fintype.card k : ℂ))‖ = (Fintype.card k : ℝ)⁻¹ := by
    rw [norm_div, norm_one, Complex.norm_natCast, one_div]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hq, hA, hB, hG]
  simp only [one_mul, mul_one]
  exact inv_mul_pow_sqrt_mul_sqrt hqpos hd1

/-! ## `d ≡ 0 (mod 3)`：`χ^d = 1` -/

/-- **立方类 Gauss 和求值**：`χ ≠ 1`、`χ³ = 1`、`χ^d = 1`（逐点）、`c_i ≠ 0` 时
`Σ_s ψ(−s)∏_i Σ_x χ(x)ψ(sc_ix) = −χ(∏c)⁻¹·G(χ)^d`。 -/
theorem sum_psi_gauss_prod_gen_cube {ψ : AddChar k ℂ} (χ : MulChar k ℂ)
    (hχ1 : χ ≠ 1) (hχ3 : χ ^ 3 = 1) (hψ : ψ ≠ 1) {d : ℕ} (hd1 : 1 ≤ d)
    (hχd : ∀ x : k, χ x ^ d = (χ x) ^ 3)
    {c : Fin d → k} (hc : ∀ i, c i ≠ 0) :
    (∑ s : k, ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x))
      = (χ (∏ i, c i))⁻¹ * (-1) * (gaussSum χ ψ) ^ d := by
  classical
  have hd0 : d ≠ 0 := by omega
  have hz : ∀ s : k, s = 0 → ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x) = 0 := by
    intro s hs
    have hzero : ∏ i, ∑ x : k, χ x * ψ (s * c i * x) = 0 := by
      rw [hs]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hd0⟩) ?_
      simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
      exact MulChar.sum_eq_zero_of_ne_one hχ1
    rw [hzero, mul_zero]
  have hterm : ∀ s : k, s ≠ 0 →
      ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x)
        = ((χ (∏ i, c i))⁻¹ * (gaussSum χ ψ) ^ d) * ψ (-s) := by
    intro s hs
    have hfac : ∀ i : Fin d, (∑ x : k, χ x * ψ (s * c i * x))
        = (χ (s * c i))⁻¹ * gaussSum χ ψ :=
      fun i => sum_mul_psi_eq_inv_mul_gaussSum χ hs (hc i)
    have hprod : (∏ i, ∑ x : k, χ x * ψ (s * c i * x))
        = (∏ i : Fin d, (χ (s * c i))⁻¹) * (gaussSum χ ψ) ^ d := by
      rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hz3 : χ s ^ 3 = 1 := by
      have h := DFunLike.congr_fun hχ3 s
      rwa [MulChar.pow_apply' χ (by norm_num : (3 : ℕ) ≠ 0) s,
        MulChar.one_apply (isUnit_iff_ne_zero.mpr hs)] at h
    have hprod2 : (∏ i : Fin d, (χ (s * c i))⁻¹) = (χ (∏ i, c i))⁻¹ := by
      rw [Finset.prod_inv_distrib, ← mulChar_prod]
      have harg : (∏ i : Fin d, (s * c i)) = s ^ d * ∏ i, c i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [harg, map_mul, map_pow, hχd s, mul_inv_rev, hz3, inv_one, mul_one]
    rw [hprod, hprod2]
    ring
  rw [← Finset.sum_erase (s := (Finset.univ : Finset k))
    (f := fun s => ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x)) (a := 0) (hz 0 rfl)]
  rw [Finset.sum_congr rfl (fun s hs => hterm s (Finset.mem_erase.mp hs).1)]
  rw [← Finset.mul_sum]
  have hsum : (∑ s ∈ (Finset.univ : Finset k).erase 0, ψ (-s)) = -1 := by
    have h := sum_psi_neg_mul_char (k := k) (ψ := ψ) (1 : MulChar k ℂ)
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (by norm_num : (-1 : k) ≠ 0)),
      one_mul, gaussSum_one_left hψ] at h
    rw [← h]
    exact Finset.sum_congr rfl fun s hs => by
      rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (Finset.mem_erase.mp hs).1), mul_one]
  rw [hsum]
  ring

/-- **分裂 `d ≡ 0 (mod 3)` 次模的首项系数**：`‖A_{d−1}‖ = (√q)^{d−2}`。 -/
theorem norm_AQ_leading_split_cubic_d0 {φ : MulChar kˣ ℂ} (hφ1 : φ ≠ 1)
    (hφ3 : φ ^ 3 = 1) {d : ℕ} (hd1 : 1 ≤ d) (hdmod : d % 3 = 0)
    {a : Fin d → k} (ha : Function.Injective a) :
    ‖AQ (kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i)))) (d - 1)‖
      = (Real.sqrt (Fintype.card k)) ^ (d - 2) := by
  classical
  set χ : MulChar k ℂ := kummerChar φ with hχ
  have hχ1 : χ ≠ 1 := kummerChar_ne_one hφ1
  have hχ3 : χ ^ 3 = 1 := kummerChar_pow_three hφ3
  have hd2 : 2 ≤ d := by omega
  have hχd : ∀ x : k, χ x ^ d = (χ x) ^ 3 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, MulChar.map_zero, zero_pow (by omega : d ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0)]
    · have hzd : χ x ^ 3 = 1 := by
        have h := DFunLike.congr_fun hχ3 x
        rwa [MulChar.pow_apply' χ (by norm_num : (3 : ℕ) ≠ 0) x,
          MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)] at h
      have hd' : d = 3 * (d / 3) := by
        have h := Nat.mod_add_div d 3
        omega
      rw [hd', pow_mul, hzd, one_pow]
  have hχinv1 : χ⁻¹ ≠ 1 := by
    intro h
    apply hχ1
    have h2 : (χ⁻¹)⁻¹ = (1 : MulChar k ℂ) := by
      rw [h, inv_one]
    rw [← h2]
    apply MulChar.ext'
    intro x
    by_cases hx : x = 0
    · rw [hx]
      simp
    · rw [MulChar.inv_apply', MulChar.inv_apply', inv_inv]
  have hc : ∀ i : Fin d, lagWeight a i ≠ 0 := by
    intro i
    rw [lagWeight]
    refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero_of_ne fun h' => hji (ha h').symm
  have hcprod : (∏ i : Fin d, lagWeight a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)
  obtain ⟨ψ, hψ⟩ := Diagonal.exists_addChar_ne_one (F := k)
  rw [AQ_split_eq_gen hd1 ha,
    sum_hyperplane_prod_mulChar χ ψ hψ (fun i => lagWeight a i),
    sum_psi_gauss_prod_gen_cube χ hχ1 hχ3 hψ hd1 hχd hc]
  have hqpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hA : ‖(χ (∏ i, lagWeight a i))⁻¹‖ = 1 := by
    rw [norm_inv, PowerFiber.norm_apply_eq_one hcprod, inv_one]
  have hB : ‖(-1 : ℂ)‖ = 1 := by norm_num
  have hG : ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card k) :=
    norm_gaussSum χ hχ1 ψ hψ
  have hq : ‖(1 / (Fintype.card k : ℂ))‖ = (Fintype.card k : ℝ)⁻¹ := by
    rw [norm_div, norm_one, Complex.norm_natCast, one_div]
  rw [norm_mul, norm_mul, norm_mul, norm_pow, hq, hA, hB, hG]
  simp only [one_mul, mul_one]
  exact inv_mul_pow_sqrt hqpos hd2

end Kummer
end FormalDerivativeRiemann
