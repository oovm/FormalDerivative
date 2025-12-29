import FormalDerivativeRiemann.KummerCubicSplitJacobi
import Mathlib.LinearAlgebra.Lagrange

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `r = 3`、`m = 3` 的 Vandermonde 恒等式（逻辑块 S5a）

设 `s = {a,b,c} ⊂ k`，`D = ∏_{a∈s}(X−a)`，`φ³ = 1`。本文件证明
`A_0 + A_1 + A_2 = 0` 的求值双射部分：

* `sum_degreeLT_split_eq_zero`：`Σ_{deg f < 3} φ(∏_{a∈s} f(a)) = 0`。

做法：`Lagrange.funEquivDegreeLT` 把 `k[X]_#s` 等同于 `s → k` 上的函数空间；
右端按 `Finset.prod_univ_sum` 分解为 `∏_{a∈s} Σ_x φ(x) = 0`。

下一步（S5b）把该和按首项系数缩放分解，得到 `(q−1)(A_0+A_1+A_2)=0`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- `φ³ = 1` 时零延拓在非零元上的三次幂为 `1`。 -/
theorem kummerChar_cube_eq_one {φ : MulChar kˣ ℂ} (hφ3 : φ ^ 3 = 1) {c : k} (hc : c ≠ 0) :
    (kummerChar φ c) ^ 3 = 1 := by
  rw [← MulChar.pow_apply' (kummerChar φ) (by norm_num : (3 : ℕ) ≠ 0) c,
    kummerChar_pow_three hφ3]
  exact MulChar.one_apply (R := k) (R' := ℂ) (x := c) (isUnit_iff_ne_zero.mpr hc)

/-- **三元 Finset 的缩放不变性**：`φ³ = 1`、`c ≠ 0`、`#s = 3` 时
`φ(∏_{a∈s} c·g(a)) = φ(∏_{a∈s} g(a))`。 -/
theorem kummerChar_scale_prod_finset {s : Finset k} (hs : s.card = 3)
    (φ : MulChar kˣ ℂ) (hφ3 : φ ^ 3 = 1) {c : k} (hc : c ≠ 0) (g : k → k) :
    kummerChar φ (∏ a ∈ s, c * g a) = kummerChar φ (∏ a ∈ s, g a) := by
  have hφc : (kummerChar φ c) ^ 3 = 1 := kummerChar_cube_eq_one hφ3 hc
  have hprod : (∏ a ∈ s, c * g a) = c ^ 3 * ∏ a ∈ s, g a := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hs]
  rw [hprod, map_mul, map_pow, hφc, one_mul]

/-- 零延拓非平凡。 -/
theorem kummerChar_ne_one {φ : MulChar kˣ ℂ} (hφ1 : φ ≠ 1) :
    (kummerChar φ : MulChar k ℂ) ≠ 1 := by
  intro h
  apply hφ1
  apply MulChar.ext'
  intro u
  have hval : (kummerChar φ : MulChar k ℂ) (u : k) = (1 : MulChar k ℂ) (u : k) :=
    congrArg (fun χ : MulChar k ℂ => χ (u : k)) h
  rw [kummerChar_apply_unit,
    MulChar.one_apply (R := k) (R' := ℂ) (x := (u : k)) (Units.isUnit u)] at hval
  rw [hval, MulChar.one_apply (R := kˣ) (R' := ℂ) (x := u)
    (isUnit_iff_exists_inv.mpr ⟨u⁻¹, mul_inv_cancel u⟩)]

/-- **次数 < 3 的仿射特征和为零**（求值双射）。 -/
theorem sum_degreeLT_split_eq_zero {s : Finset k} (hs : s.card = 3)
    (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1) :
    (∑ f : Polynomial.degreeLT k 3, kummerChar φ (∏ a ∈ s, f.1.eval a)) = 0 := by
  classical
  have hvs : Set.InjOn (fun x : k => x) (↑s : Set k) := fun _ _ _ _ h => h
  let e := Lagrange.funEquivDegreeLT (s := s) (v := fun x : k => x) hvs
  have hmain : (∑ f : Polynomial.degreeLT k s.card,
      kummerChar φ (∏ a ∈ s, f.1.eval a)) = 0 := by
    have hsum : (∑ f : Polynomial.degreeLT k s.card,
        kummerChar φ (∏ a ∈ s, f.1.eval a))
        = ∑ y : s → k, ∏ a : s, kummerChar φ (y a) := by
      refine Fintype.sum_equiv e.toEquiv
        (fun f : Polynomial.degreeLT k s.card =>
          kummerChar φ (∏ a ∈ s, f.1.eval a))
        (fun y : s → k => ∏ a : s, kummerChar φ (y a)) ?_
      intro f
      change kummerChar φ (∏ a ∈ s, f.1.eval a)
        = ∏ a : s, kummerChar φ (f.1.eval a)
      rw [Finset.prod_coe_sort (s := s)
        (f := fun x : k => kummerChar φ (f.1.eval x)), ← map_prod]
    rw [hsum]
    rw [← Fintype.piFinset_univ]
    rw [← Finset.prod_univ_sum (fun _ : s => (Finset.univ : Finset k))
      (fun _ x => kummerChar φ x)]
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₀, ha₀⟩ := hsne
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨a₀, ha₀⟩)
      (MulChar.sum_eq_zero_of_ne_one (kummerChar_ne_one hφ1))
  rw [← hs]
  exact hmain

end Kummer
end FormalDerivativeRiemann
