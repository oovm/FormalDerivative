import FormalDerivativeRiemann.KummerQuarticHyperplane
import FormalDerivativeRiemann.LagrangeLead
import FormalDerivativeRiemann.LInverseRoots
import FormalDerivativeRiemann.SplitLead
import FormalDerivativeRiemann.KummerCubicSplitVandermonde
import FormalDerivativeRiemann.CriticalLineGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 分裂任意次数模的首项系数（逻辑块 S6e）

把 S6c 的 `d = 4` 推广到**任意次数** `d`：

设 `D = ∏_{i∈Fin d}(X − a_i)`（`a_i` 互异），`χ = kummerChar φ` 满足
`χ^d = χ`（逐点）、`χ ≠ 1`。则

* `sum_psi_gauss_prod_gen`：`Σ_s ψ(−s)∏_i Σ_x χ(x)ψ(sc_ix) = χ⁻¹(∏c)·χ⁻¹(−1)·G(χ)^d·G(χ⁻¹)`；
* `AQ_split_eq_gen`：`A_{d−1} = Σ_{Σc_iy_i=1}∏χ(y_i)`；
* **`norm_AQ_leading_split_gen`：`‖A_{d−1}‖ = (√q)^{d−1}`**；
* `norm_AQ_leading_split_cubic`：`φ³ = 1` 且 `d ≡ 1 (mod 3)` 时的实例。

这覆盖所有 `d ≡ 1 (mod m)` 的分裂 Kummer 覆盖 `y^m = D(x)`：L 因子的
**首项系数模长 = q^{(d−1)/2}**（配合 S6b 的装配，临界线只剩逐根上界）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-! ## 任意次数的 Gauss 和求值 -/

/-- **任意次数超平面的 Gauss 和求值**：`χ ≠ 1`、`χ^d = χ`（逐点）且 `c_i ≠ 0` 时
`Σ_s ψ(−s)∏_i Σ_x χ(x)ψ(sc_ix) = χ⁻¹(∏c)·χ⁻¹(−1)·G(χ)^d·G(χ⁻¹)`。 -/
theorem sum_psi_gauss_prod_gen {ψ : AddChar k ℂ} (χ : MulChar k ℂ)
    (hχ1 : χ ≠ 1) {d : ℕ} (hχd : ∀ x : k, χ x ^ d = χ x)
    {c : Fin d → k} (hc : ∀ i, c i ≠ 0) :
    (∑ s : k, ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x))
      = χ⁻¹ (∏ i, c i) * χ⁻¹ (-1) * (gaussSum χ ψ) ^ d * gaussSum χ⁻¹ ψ := by
  classical
  have hd0 : d ≠ 0 := by
    intro h0
    have h := hχd 0
    rw [h0, pow_zero, MulChar.map_zero] at h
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
        = (χ⁻¹ (∏ i, c i) * (gaussSum χ ψ) ^ d) * (ψ (-s) * χ⁻¹ s) := by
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
    have hprod2 : (∏ i : Fin d, (χ (s * c i))⁻¹) = χ⁻¹ (∏ i, c i) * χ⁻¹ s := by
      rw [Finset.prod_inv_distrib, ← mulChar_prod]
      have harg : (∏ i : Fin d, (s * c i)) = s ^ d * ∏ i, c i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [harg, map_mul, map_pow, hχd, mul_inv_rev,
        ← mulChar_inv_apply_eq_inv χ hcprod, ← mulChar_inv_apply_eq_inv χ hs]
    rw [hprod, hprod2]
    ring
  rw [← Finset.sum_erase (s := (Finset.univ : Finset k))
    (f := fun s => ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x)) (a := 0) (hz 0 rfl)]
  rw [Finset.sum_congr rfl (fun s hs => hterm s (Finset.mem_erase.mp hs).1)]
  rw [← Finset.mul_sum, sum_psi_neg_mul_char χ⁻¹]
  ring

/-! ## 任意次数的 AQ 桥 -/

/-- **分裂任意次数模的 `A_{d−1}` = 超平面特征和**。 -/
theorem AQ_split_eq_gen {φ : MulChar kˣ ℂ} {d : ℕ} (hd1 : 1 ≤ d)
    {a : Fin d → k} (ha : Function.Injective a) :
    AQ (kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i)))) (d - 1)
      = ∑ y : Fin d → k, if ∑ i, lagWeight a i * y i = 1 then
          ∏ i, kummerChar φ (y i) else 0 := by
  classical
  rw [AQ, sum_monicFinsetQ]
  have hterm : ∀ f : {f : k[X] // f.Monic ∧ f.natDegree = d - 1},
      kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i))) f.1
        = ∏ i, kummerChar φ (f.1.eval (a i)) := by
    intro f
    unfold kummerRes
    rw [resultant_split_prod (d := d) hd1 (a := a) (f := f.1) f.2.2]
    exact mulChar_prod (kummerChar φ) Finset.univ (fun i => f.1.eval (a i))
  rw [Finset.sum_congr rfl (fun f _ => hterm f)]
  rw [Fintype.sum_equiv (monicEquivHyperplane (d := d) hd1 ha)
    (fun f : {f : k[X] // f.Monic ∧ f.natDegree = d - 1} =>
      ∏ i, kummerChar φ (f.1.eval (a i)))
    (fun y : {y : Fin d → k // ∑ i, lagWeight a i * y i = 1} =>
      ∏ i, kummerChar φ (y.1 i))
    (fun f => rfl)]
  rw [← Finset.sum_filter (s := (Finset.univ : Finset (Fin d → k)))
    (p := fun y => ∑ i, lagWeight a i * y i = 1)
    (f := fun y => ∏ i, kummerChar φ (y i))]
  exact (Finset.sum_subtype
    (s := (Finset.univ : Finset (Fin d → k)).filter
      (fun y => ∑ i, lagWeight a i * y i = 1))
    (p := fun y => ∑ i, lagWeight a i * y i = 1)
    (f := fun y => ∏ i, kummerChar φ (y i))
    (fun y => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])).symm

/-! ## 首项系数模长：任意次数 -/

/-- 纯算术：`q⁻¹·((√q)^d·√q) = (√q)^{d−1}`（`d ≥ 1`）。 -/
theorem inv_mul_pow_sqrt_mul_sqrt {q : ℝ} (hq : 0 < q) {d : ℕ} (hd1 : 1 ≤ d) :
    q⁻¹ * ((Real.sqrt q) ^ d * Real.sqrt q) = (Real.sqrt q) ^ (d - 1) := by
  have hA : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  rw [show d = (d - 1) + 1 from (Nat.sub_add_cancel hd1).symm, pow_succ]
  calc q⁻¹ * ((Real.sqrt q ^ (d - 1) * Real.sqrt q) * Real.sqrt q)
      = q⁻¹ * (Real.sqrt q ^ (d - 1) * (Real.sqrt q * Real.sqrt q)) := by ring
    _ = q⁻¹ * (Real.sqrt q ^ (d - 1) * q) := by
        rw [show Real.sqrt q * Real.sqrt q = q from by rw [← pow_two, hsq]]
    _ = (Real.sqrt q) ^ (d - 1) := by
        field_simp

/-- **分裂任意次数模的首项系数模长**：`‖A_{d−1}‖ = (√q)^{d−1}`。 -/
theorem norm_AQ_leading_split_gen {φ : MulChar kˣ ℂ} (hφ1 : φ ≠ 1) {d : ℕ}
    (hd1 : 1 ≤ d) (hχd : ∀ x : k, kummerChar φ x ^ d = kummerChar φ x)
    {a : Fin d → k} (ha : Function.Injective a) :
    ‖AQ (kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i)))) (d - 1)‖
      = (Real.sqrt (Fintype.card k)) ^ (d - 1) := by
  classical
  set χ : MulChar k ℂ := kummerChar φ with hχ
  have hχ1 : χ ≠ 1 := kummerChar_ne_one hφ1
  have hχd' : ∀ x : k, χ x ^ d = χ x := hχd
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
    sum_psi_gauss_prod_gen χ hχ1 hχd' hc]
  have hqpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hA : ‖χ⁻¹ (∏ i, lagWeight a i)‖ = 1 :=
    PowerFiber.norm_apply_eq_one hcprod
  have hB : ‖χ⁻¹ (-1 : k)‖ = 1 :=
    PowerFiber.norm_apply_eq_one (by norm_num : (-1 : k) ≠ 0)
  have hG : ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card k) :=
    norm_gaussSum χ hχ1 ψ hψ
  have hG' : ‖gaussSum χ⁻¹ ψ‖ = Real.sqrt (Fintype.card k) :=
    norm_gaussSum χ⁻¹ hχinv1 ψ hψ
  have hq : ‖(1 / (Fintype.card k : ℂ))‖ = (Fintype.card k : ℝ)⁻¹ := by
    rw [norm_div, norm_one, Complex.norm_natCast, one_div]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hq, hA, hB, hG, hG']
  simp only [one_mul, mul_one]
  exact inv_mul_pow_sqrt_mul_sqrt hqpos hd1

/-! ## `m = 3` 实例：`d ≡ 1 (mod 3)` -/

/-- `χ^3 = 1` 且 `d ≡ 1 (mod 3)` 时 `χ^d = χ`（逐点）。 -/
theorem kummerChar_pow_eq_self_of_mod {φ : MulChar kˣ ℂ} (hφ3 : φ ^ 3 = 1)
    {d : ℕ} (hdmod : d % 3 = 1) :
    ∀ x : k, kummerChar φ x ^ d = kummerChar φ x := by
  classical
  have hχ3 : (kummerChar φ : MulChar k ℂ) ^ 3 = 1 := kummerChar_pow_three hφ3
  have hd' : d = 3 * (d / 3) + 1 := by
    have h := Nat.mod_add_div d 3
    omega
  have hd0 : d ≠ 0 := by omega
  intro x
  by_cases hx : x = 0
  · rw [hx, MulChar.map_zero]
    exact zero_pow hd0
  · have hx3 : kummerChar φ x ^ 3 = 1 := by
      have h := DFunLike.congr_fun hχ3 x
      rwa [MulChar.pow_apply' (kummerChar φ) (by norm_num : (3 : ℕ) ≠ 0) x,
        MulChar.one_apply (show IsUnit x from isUnit_iff_ne_zero.mpr hx)] at h
    rw [hd']
    simp only [pow_add, pow_mul, hx3, one_pow, one_mul, pow_one]

/-- **分裂 `d ≡ 1 (mod 3)` 次模的首项系数**：`‖A_{d−1}‖ = (√q)^{d−1}`。 -/
theorem norm_AQ_leading_split_cubic {φ : MulChar kˣ ℂ} (hφ1 : φ ≠ 1)
    (hφ3 : φ ^ 3 = 1) {d : ℕ} (hd1 : 1 ≤ d) (hdmod : d % 3 = 1)
    {a : Fin d → k} (ha : Function.Injective a) :
    ‖AQ (kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i)))) (d - 1)‖
      = (Real.sqrt (Fintype.card k)) ^ (d - 1) :=
  norm_AQ_leading_split_gen hφ1 hd1
    (kummerChar_pow_eq_self_of_mod hφ3 hdmod) ha

end Kummer

/-- **分裂 L 多项式的 RH 装配（任意次数）**：若逆根 `α_i` 逐项 `‖α_i‖ ≤ √q`
且乘积达到 `(√q)^card`，则每个零点 `u` 满足 `‖u‖² = q⁻¹`。 -/
theorem normSq_eq_inv_of_split_prod {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (α : ι → ℂ)
    (hle : ∀ i, ‖α i‖ ≤ Real.sqrt q)
    (hprod : ∏ i, ‖α i‖ = (Real.sqrt q) ^ Fintype.card ι)
    {u : ℂ} (hu : ∏ i, (1 - α i * u) = 0) :
    ‖u‖ ^ 2 = q⁻¹ := by
  classical
  rw [Finset.prod_eq_zero_iff] at hu
  obtain ⟨i, -, hi⟩ := hu
  have hprod' : (Real.sqrt q) ^ Fintype.card ι ≤ ∏ i, ‖α i‖ := le_of_eq hprod.symm
  have hall : ∀ j, ‖α j‖ = Real.sqrt q :=
    eq_of_prod_eq_pow_of_le (c := fun j => ‖α j‖) (C := Real.sqrt q)
      (fun j => norm_nonneg _) (Real.sqrt_pos.mpr hq) hle hprod'
  have hne : α i ≠ 0 := by
    intro h0
    rw [h0, zero_mul, sub_zero] at hi
    exact one_ne_zero hi
  have hmul : α i * u = 1 := by linear_combination -hi
  have hu' : u = (α i)⁻¹ := (inv_eq_of_mul_eq_one_right hmul).symm
  rw [hu', norm_inv, hall i, inv_pow, Real.sq_sqrt hq.le]

end FormalDerivativeRiemann
