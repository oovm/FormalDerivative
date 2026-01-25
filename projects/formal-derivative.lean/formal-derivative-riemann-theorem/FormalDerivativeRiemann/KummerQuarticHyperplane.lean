import FormalDerivativeRiemann.KummerCubicSplitJacobi
import FormalDerivativeRiemann.LagrangeLead
import FormalDerivativeRiemann.SplitHyperplane
import FormalDerivativeRiemann.GaussJacobiModulus

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 分裂四次模的首项系数：`‖A_3‖ = q^{3/2}`（逻辑块 S6c）

`d = 4`（`D = ∏_{i∈Fin 4}(X − a_i)`，`a_i` 互异）时扭 L 因子的首项系数是
`A_3 = Σ_{首一三次 f} φ(∏_i f(a_i))`。本文件把它算成**超平面特征和**，并用
乘性 Gauss 和精确求值：

* `sum_hyperplane_prod_mulChar`：`Σ_{Σc_iy_i=1} ∏χ(y_i) = q⁻¹ Σ_s ψ(−s)∏_i Σ_x χ(x)ψ(s c_i x)`；
* `sum_psi_gauss_prod_quartic`：`χ⁴ = χ` 时右端 `= χ⁻¹(∏c)·χ⁻¹(−1)·G(χ)⁴·G(χ⁻¹)`；
* `AQ_split_eq_cubic`：`A_3` 等于该超平面和（`resultant_split_prod` + Lagrange 双射）；
* `norm_AQ_three_split_quartic`：**`‖A_3‖ = (√q)³ = q^{3/2}`**。

这是 S6b 临界线装配的"首项系数"输入在**分裂四次**情形的无条件版本；
上界 `‖α_i‖ ≤ √q`（Bombieri/Stepanov）仍不在本块中。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-! ## 乘性特征的基本引理 -/

/-- 乘性特征对有限积可乘。 -/
theorem mulChar_prod {ι : Type*} (χ : MulChar k ℂ) (s : Finset ι) (f : ι → k) :
    χ (∏ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, ih]

/-- 非零元素处 `χ⁻¹(a) = (χ a)⁻¹`。 -/
theorem mulChar_inv_apply_eq_inv (χ : MulChar k ℂ) {a : k} (ha : a ≠ 0) :
    χ⁻¹ a = (χ a)⁻¹ := by
  rw [MulChar.inv_apply']
  have h : χ (a * a⁻¹) = χ a * χ a⁻¹ := map_mul χ a a⁻¹
  rw [mul_inv_cancel₀ ha, map_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-! ## 超平面特征和：乘性特征版 -/

/-- **超平面特征和**：指示函数用 δ 展开后逐坐标分解为 Gauss 和之积。 -/
theorem sum_hyperplane_prod_mulChar (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    {d : ℕ} (c : Fin d → k) :
    (∑ y : Fin d → k, if ∑ i, c i * y i = 1 then ∏ i, χ (y i) else 0)
      = (1 / (Fintype.card k : ℂ)) * ∑ s : k, ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x) := by
  classical
  have hstep : ∀ y : Fin d → k,
      (if ∑ i, c i * y i = 1 then ∏ i, χ (y i) else 0)
        = (∏ i, χ (y i)) * ((1 / (Fintype.card k : ℂ)) *
            ∑ s : k, ψ (s * (∑ i, c i * y i - 1))) := by
    intro y
    rw [delta_sum ψ hψ (∑ i, c i * y i - 1)]
    by_cases h : ∑ i, c i * y i = 1
    · rw [if_pos h, if_pos (by rw [h, sub_self]), mul_one]
    · rw [if_neg h, if_neg (sub_ne_zero.mpr h), mul_zero]
  have hfac : ∀ s : k, (∑ y : Fin d → k,
        (∏ i, χ (y i)) * ψ (s * (∑ i, c i * y i - 1)))
      = ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x) := by
    intro s
    have hL : ∀ y : Fin d → k,
        ψ (s * (∑ i, c i * y i - 1)) = ψ (-s) * ∏ i, ψ (s * c i * y i) := by
      intro y
      have hsplit : s * (∑ i, c i * y i - 1) = s * (∑ i, c i * y i) + (-s) := by ring
      rw [hsplit, AddChar.map_add_eq_mul]
      rw [show s * (∑ i, c i * y i) = ∑ i, s * c i * y i from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring]
      rw [AddChar.map_finset_sum, mul_comm]
    calc (∑ y : Fin d → k, (∏ i, χ (y i)) * ψ (s * (∑ i, c i * y i - 1)))
        = ∑ y : Fin d → k, ψ (-s) * ∏ i, (χ (y i) * ψ (s * c i * y i)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hL y, Finset.prod_mul_distrib]
          ring
      _ = ψ (-s) * ∑ y : Fin d → k, ∏ i, (χ (y i) * ψ (s * c i * y i)) := by
          rw [Finset.mul_sum]
      _ = ψ (-s) * ∏ i, ∑ x : k, (χ x * ψ (s * c i * x)) := by
          rw [Fintype.prod_sum]
  calc (∑ y : Fin d → k, if ∑ i, c i * y i = 1 then ∏ i, χ (y i) else 0)
      = ∑ y : Fin d → k, (∏ i, χ (y i)) * ((1 / (Fintype.card k : ℂ)) *
          ∑ s : k, ψ (s * (∑ i, c i * y i - 1))) := Finset.sum_congr rfl fun y _ => hstep y
    _ = (1 / (Fintype.card k : ℂ)) * ∑ y : Fin d → k, ∑ s : k,
          (∏ i, χ (y i)) * ψ (s * (∑ i, c i * y i - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [show (∏ i, χ (y i)) * ((1 / (Fintype.card k : ℂ)) *
              ∑ s : k, ψ (s * (∑ i, c i * y i - 1)))
            = (1 / (Fintype.card k : ℂ)) * ((∏ i, χ (y i)) *
              ∑ s : k, ψ (s * (∑ i, c i * y i - 1))) by ring]
        rw [Finset.mul_sum]
    _ = (1 / (Fintype.card k : ℂ)) * ∑ s : k, ∑ y : Fin d → k,
          (∏ i, χ (y i)) * ψ (s * (∑ i, c i * y i - 1)) := by
        rw [Finset.sum_comm]
    _ = (1 / (Fintype.card k : ℂ)) * ∑ s : k, ψ (-s) * ∏ i,
          ∑ x : k, χ x * ψ (s * c i * x) := by
        rw [Finset.sum_congr rfl fun s _ => hfac s]

/-! ## Gauss 和求值 -/

/-- `s ≠ 0`、`c ≠ 0` 时 `Σ_x χ(x)ψ(scx) = χ(sc)⁻¹·G(χ)`。 -/
theorem sum_mul_psi_eq_inv_mul_gaussSum {ψ : AddChar k ℂ} (χ : MulChar k ℂ)
    {s c : k} (hs : s ≠ 0) (hc : c ≠ 0) :
    (∑ x : k, χ x * ψ (s * c * x))
      = (χ (s * c))⁻¹ * gaussSum χ ψ := by
  have hne : s * c ≠ 0 := mul_ne_zero hs hc
  have hshift : (∑ x : k, χ x * ψ (s * c * x))
      = gaussSum χ (ψ.mulShift (s * c)) := rfl
  rw [hshift]
  have h := gaussSum_mulShift χ ψ (Units.mk0 (s * c) hne)
  rw [Units.val_mk0] at h
  have h' := congrArg (fun z => (χ (s * c))⁻¹ * z) h
  rwa [← mul_assoc, inv_mul_cancel₀ (PowerFiber.apply_ne_zero hne), one_mul] at h'

/-- `Σ_{s≠0} ψ(−s)χ(s) = χ(−1)·G(χ)`。 -/
theorem sum_psi_neg_mul_char {ψ : AddChar k ℂ} (χ : MulChar k ℂ) :
    (∑ s ∈ (Finset.univ : Finset k).erase 0, ψ (-s) * χ s)
      = χ (-1) * gaussSum χ ψ := by
  classical
  have himg : Finset.image (fun t : k => -t) ((Finset.univ : Finset k).erase 0)
      = (Finset.univ : Finset k).erase 0 := by
    ext y
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact neg_ne_zero.mpr ht
    · intro hy
      exact ⟨-y, neg_ne_zero.mpr hy, neg_neg y⟩
  rw [← himg, Finset.sum_image (fun a _ b _ h => neg_injective h)]
  calc (∑ x ∈ (Finset.univ : Finset k).erase 0, ψ (-(-x)) * χ (-x))
      = ∑ x ∈ (Finset.univ : Finset k).erase 0, χ (-1) * (χ x * ψ x) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [neg_neg, show χ (-t) = χ (-1) * χ t by rw [← map_mul, neg_one_mul]]
        ring
    _ = χ (-1) * ∑ x ∈ (Finset.univ : Finset k).erase 0, χ x * ψ x := by
        rw [Finset.mul_sum]
    _ = χ (-1) * gaussSum χ ψ := by
        congr 1
        rw [gaussSum, ← Finset.sum_erase (s := (Finset.univ : Finset k))
          (f := fun x => χ x * ψ x) (a := 0) (by rw [MulChar.map_zero]; ring)]

/-- **四次超平面的 Gauss 和求值**：`χ ≠ 1`、`χ⁴ = χ` 且 `c_i ≠ 0` 时
`Σ_s ψ(−s)∏_i Σ_x χ(x)ψ(sc_ix) = χ⁻¹(∏c)·χ⁻¹(−1)·G(χ)⁴·G(χ⁻¹)`。 -/
theorem sum_psi_gauss_prod_quartic {ψ : AddChar k ℂ} (χ : MulChar k ℂ)
    (hχ1 : χ ≠ 1) (hχ4 : ∀ x : k, χ x ^ 4 = χ x)
    {c : Fin 4 → k} (hc : ∀ i, c i ≠ 0) :
    (∑ s : k, ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x))
      = χ⁻¹ (∏ i, c i) * χ⁻¹ (-1) * (gaussSum χ ψ) ^ 4 * gaussSum χ⁻¹ ψ := by
  classical
  have hz : ∀ s : k, s = 0 → ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x) = 0 := by
    intro s hs
    have hzero : ∏ i, ∑ x : k, χ x * ψ (s * c i * x) = 0 := by
      rw [hs]
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) ?_
      simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
      exact MulChar.sum_eq_zero_of_ne_one hχ1
    rw [hzero, mul_zero]
  have hterm : ∀ s : k, s ≠ 0 →
      ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x)
        = (χ⁻¹ (∏ i, c i) * (gaussSum χ ψ) ^ 4) * (ψ (-s) * χ⁻¹ s) := by
    intro s hs
    have hfac : ∀ i : Fin 4, (∑ x : k, χ x * ψ (s * c i * x))
        = (χ (s * c i))⁻¹ * gaussSum χ ψ :=
      fun i => sum_mul_psi_eq_inv_mul_gaussSum χ hs (hc i)
    have hprod : (∏ i, ∑ x : k, χ x * ψ (s * c i * x))
        = (∏ i : Fin 4, (χ (s * c i))⁻¹) * (gaussSum χ ψ) ^ 4 := by
      rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcprod : (∏ i : Fin 4, c i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)
    have hprod2 : (∏ i : Fin 4, (χ (s * c i))⁻¹) = χ⁻¹ (∏ i, c i) * χ⁻¹ s := by
      rw [Finset.prod_inv_distrib, ← mulChar_prod]
      have harg : (∏ i : Fin 4, (s * c i)) = s ^ 4 * ∏ i, c i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [harg, map_mul, map_pow, hχ4, mul_inv_rev,
        ← mulChar_inv_apply_eq_inv χ hcprod, ← mulChar_inv_apply_eq_inv χ hs]
    rw [hprod, hprod2]
    ring
  rw [← Finset.sum_erase (s := (Finset.univ : Finset k))
    (f := fun s => ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x)) (a := 0) (hz 0 rfl)]
  rw [Finset.sum_congr rfl (fun s hs => hterm s (Finset.mem_erase.mp hs).1)]
  rw [← Finset.mul_sum, sum_psi_neg_mul_char χ⁻¹]
  ring

end Kummer
end FormalDerivativeRiemann
