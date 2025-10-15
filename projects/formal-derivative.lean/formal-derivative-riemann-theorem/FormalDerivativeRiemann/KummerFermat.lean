import FormalDerivativeRiemann.KummerPowerFiber
import FormalDerivativeRiemann.DiagonalQuadFiber
import FormalDerivativeRiemann.GaussJacobiModulus

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Fermat 型曲线的 Jacobi 展开（逻辑块 F3-b）

`ψ` 为 `d` 阶特征、`c ≠ 0` 时：

`Σ_x χ(x^d − c) = Σ_{1 ≤ j < d} (ψ^j(c)·χ(c)·χ(−1)) · J(χ, ψ^j)`

证明：按 `y = x^d` 分组（F3-a 的 `fiber_pow_char` 给纤维
`#{x : x^d = y} = Σ_{j<d} (ψ y)^j`）→ `j = 0` 项是平移后的非平凡特征和（0）→
`j ≥ 1` 项换元 `y = c(1 − t)` 把 `χ(y − c)` 拆成 `χ(c)χ(−1)χ(t)`，
`ψ(y)^j` 拆成 `ψ(c)^j ψ(1−t)^j = (ψ^j)(c)(ψ^j)(1−t)`，恰为 `J(χ, ψ^j)` 的项。

下一块（F3-c）对每项取模长得 `(d−1)√q`，从而 Fermat 曲线 `y^m = x^d − c`
满足 `‖N_aff − q‖ ≤ (m−1)(d−1)√q = 2g√q`。
-/

namespace FormalDerivativeRiemann
namespace PowerFiber

open Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `Icc 1 (d−1) = (range d).erase 0`（`d > 0`）。 -/
theorem Icc_one_pred_eq_erase_range (d : ℕ) (hd : 0 < d) :
    Finset.Icc 1 (d - 1) = (Finset.range d).erase 0 := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
  omega

/-- **Fermat 型 Jacobi 展开**。 -/
theorem sum_pow_sub_jacobi {χ ψ : MulChar F ℂ} {d : ℕ}
    (hχne : χ ≠ 1) (hψ : orderOf ψ = d) {c : F} (hc : c ≠ 0) :
    (∑ x : F, χ (x ^ d - c)) =
      ∑ j ∈ Finset.Icc 1 (d - 1),
        ((ψ ^ j) c * χ c * χ (-1)) * jacobiSum χ (ψ ^ j) := by
  classical
  have hd0 : 0 < d := hψ ▸ orderOf_pos ψ
  calc (∑ x : F, χ (x ^ d - c))
      _ = ∑ x : F, ∑ y : F, if y = x ^ d then χ (y - c) else 0 := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      _ = ∑ y : F, ∑ x : F, if y = x ^ d then χ (y - c) else 0 := Finset.sum_comm
      _ = ∑ y : F, (∑ x : F, if y = x ^ d then (1 : ℂ) else 0) * χ (y - c) := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            by_cases hyx : y = x ^ d
            · rw [if_pos hyx, if_pos hyx, one_mul]
            · rw [if_neg hyx, if_neg hyx, zero_mul]
      _ = ∑ y : F, (∑ j ∈ Finset.range d, (ψ y) ^ j) * χ (y - c) := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            have h1 : (∑ x : F, if y = x ^ d then (1 : ℂ) else 0)
                = ((Finset.univ.filter (fun x : F => x ^ d = y)).card : ℂ) := by
              rw [show (∑ x : F, if y = x ^ d then (1 : ℂ) else 0)
                  = ∑ x : F, if x ^ d = y then (1 : ℂ) else 0 from
                    Finset.sum_congr rfl (fun x _ => by
                      by_cases hxy : x ^ d = y
                      · rw [if_pos hxy.symm, if_pos hxy]
                      · rw [if_neg (fun h => hxy h.symm), if_neg hxy])]
              rw [← Finset.sum_filter (p := fun x : F => x ^ d = y),
                Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [h1, ← Diagonal.natCard_eq_filter_card, fiber_pow_char hψ y]
      _ = ∑ j ∈ Finset.range d, ∑ y : F, (ψ y) ^ j * χ (y - c) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_mul]
      _ = ∑ j ∈ Finset.Icc 1 (d - 1), ∑ y : F, (ψ y) ^ j * χ (y - c) := by
            have hIcc := Icc_one_pred_eq_erase_range d hd0
            have hsplit : (∑ j ∈ Finset.range d, ∑ y : F, (ψ y) ^ j * χ (y - c))
                = (∑ y : F, (ψ y) ^ 0 * χ (y - c)) +
                    ∑ j ∈ Finset.Icc 1 (d - 1),
                      ∑ y : F, (ψ y) ^ j * χ (y - c) := by
              rw [← Finset.sum_erase_add (Finset.range d)
                (fun j => ∑ y : F, (ψ y) ^ j * χ (y - c))
                (Finset.mem_range.mpr hd0), add_comm, ← hIcc]
            rw [hsplit]
            have h0 : (∑ y : F, (ψ y) ^ 0 * χ (y - c)) = 0 := by
              have h1 : (∑ y : F, (ψ y) ^ 0 * χ (y - c))
                  = ∑ y : F, χ (y - c) := by
                refine Finset.sum_congr rfl (fun y _ => ?_)
                rw [pow_zero, one_mul]
              rw [h1]
              let e2 : Equiv F F :=
                ⟨fun y => y - c, fun w => w + c, fun y => by ring, fun w => by ring⟩
              have hcoe2 : ∀ y : F, e2 y = y - c := fun y => rfl
              have h2 : (∑ y : F, χ (y - c)) = ∑ w : F, χ w := by
                calc (∑ y : F, χ (y - c)) = ∑ y : F, χ (e2 y) :=
                      Finset.sum_congr rfl (fun y _ => by rw [hcoe2 y])
                  _ = ∑ w : F, χ w := e2.sum_comp (fun w : F => χ w)
              rw [h2, MulChar.sum_eq_zero_of_ne_one hχne]
            rw [h0, zero_add]
      _ = ∑ j ∈ Finset.Icc 1 (d - 1),
            ((ψ ^ j) c * χ c * χ (-1)) * jacobiSum χ (ψ ^ j) := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hj0 : j ≠ 0 := Nat.ne_of_gt hj1
            have hre : (∑ y : F, (ψ y) ^ j * χ (y - c))
                = ∑ t : F, (ψ (c * (1 - t))) ^ j * χ (c * (1 - t) - c) := by
              let e : Equiv F F :=
                { toFun := fun t => c * (1 - t)
                  invFun := fun y => 1 - y / c
                  left_inv := fun t => by
                    show 1 - c * (1 - t) / c = t
                    field_simp
                    ring
                  right_inv := fun y => by
                    show c * (1 - (1 - y / c)) = y
                    field_simp
                    ring }
              have hcoe : ∀ t : F, e t = c * (1 - t) := fun t => rfl
              refine ((e.sum_comp (fun y : F => (ψ y) ^ j * χ (y - c))).symm).trans ?_
              refine Finset.sum_congr rfl (fun t _ => ?_)
              rw [hcoe t]
            rw [hre]
            have hterm : ∀ t : F, (ψ (c * (1 - t))) ^ j * χ (c * (1 - t) - c)
                = ((ψ ^ j) c * χ c * χ (-1)) * (χ t * (ψ ^ j) (1 - t)) := by
              intro t
              have h1 : ψ (c * (1 - t)) = ψ c * ψ (1 - t) := map_mul ψ c (1 - t)
              have h2 : c * (1 - t) - c = c * (-t) := by ring
              have h3 : χ (c * (-t)) = χ c * χ (-t) := map_mul χ c (-t)
              have h4 : χ (-t) = χ (-1) * χ t := by
                rw [show -t = (-1) * t by ring, map_mul]
              have h5 : (ψ (c * (1 - t))) ^ j = (ψ c) ^ j * (ψ (1 - t)) ^ j := by
                rw [h1, mul_pow]
              have h6 : (ψ ^ j) c = (ψ c) ^ j := MulChar.pow_apply' ψ hj0 c
              have h7 : (ψ ^ j) (1 - t) = (ψ (1 - t)) ^ j :=
                MulChar.pow_apply' ψ hj0 (1 - t)
              rw [h5, h2, h3, h4, h6, h7]
              ring
            have hfinal : (∑ t : F, χ t * (ψ ^ j) (1 - t)) = jacobiSum χ (ψ ^ j) := by
              rw [jacobiSum]
            rw [Finset.sum_congr rfl (fun t _ => hterm t), ← Finset.mul_sum, hfinal]

end PowerFiber
end FormalDerivativeRiemann
