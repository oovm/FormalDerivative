import FormalDerivativeRiemann.KummerCubicIrreducibleAQ
import FormalDerivativeRiemann.KummerCubicSplitOrbit

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般三次模的 `A_0 + A_1 + A_2 = 0`（逻辑块 S5d-2a）

对任意首一三次 `D`（分裂或不可约）与 `φ³ = 1` 非平凡，只要外层结式和

`S = Σ_{deg r < 3} φ(Res(D, r))`

为零，就有 `A_0 + A_1 + A_2 = 0`。证明与 S5b 相同的缩放轨道分解：

* `r ↦ (lc r, C (lc r)⁻¹ * r)` 把 `degreeLT 3 ∖ {0}` 等同于 `kˣ × MonicLt3`；
* 结式对第一变元齐性 `Res(D, C c · g) = c³·Res(D, g)`，而 `φ(c³) = (φ c)³ = 1`；
* 于是 `S = φ(Res(D,0)) + (q−1)·Σ_{MonicLt3} φ(Res(D,g))`，
  `Σ_{MonicLt3} = A_0 + A_1 + A_2`（与 S5b-2 相同的 sigma 分解）。

`S = 0` 的两个来源：分裂情形（S5a 的 Vandermonde 零和）与不可约情形
（S5d-1 的范数正交性）。本块只做从 `S = 0` 到恒等式的代数部分。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-! ## 首一结式的转置与缩放 -/

/-- 结式转置只差 `φ(−1) = 1` 的符号：`φ(Res(f,D)) = φ(Res(D,f))`。 -/
theorem kummerChar_resultant_comm_monic {D f : k[X]}
    (hdeg : D.natDegree = 3) (φ : MulChar kˣ ℂ) (hφ3 : φ ^ 3 = 1) :
    kummerChar φ (Polynomial.resultant f D)
      = kummerChar φ (Polynomial.resultant D f) := by
  have hsign : kummerChar φ ((-1 : k) ^ (f.natDegree * 3)) = 1 := by
    rw [map_pow, kummerChar_neg_one_eq_one_of_pow_three hφ3, one_pow]
  have hres : Polynomial.resultant f D
      = (-1 : k) ^ (f.natDegree * 3) * Polynomial.resultant D f := by
    rw [show Polynomial.resultant f D
        = Polynomial.resultant f D f.natDegree D.natDegree from rfl,
      Polynomial.resultant_comm f D f.natDegree D.natDegree, hdeg]
  rw [hres, map_mul, hsign, one_mul]

/-- 缩放不变性：`φ(Res(D, c·g)) = φ(Res(D, g))`（`c ≠ 0`、`φ³=1`、`deg D = 3`）。 -/
theorem kummerChar_resultant_scale {D : k[X]} (hdeg : D.natDegree = 3)
    (φ : MulChar kˣ ℂ) (hφ3 : φ ^ 3 = 1) {c : k} (hc : c ≠ 0) (g : k[X]) :
    kummerChar φ (Polynomial.resultant D (Polynomial.C c * g))
      = kummerChar φ (Polynomial.resultant D g) := by
  have hres : Polynomial.resultant D (Polynomial.C c * g)
      = c ^ 3 * Polynomial.resultant D g := by
    rw [show Polynomial.resultant D (Polynomial.C c * g)
        = Polynomial.resultant D (Polynomial.C c * g) D.natDegree
            (Polynomial.C c * g).natDegree from rfl,
      Polynomial.natDegree_C_mul hc,
      Polynomial.resultant_C_mul_right (f := D) (g := g) (m := D.natDegree)
        (n := g.natDegree) (r := c),
      hdeg]
  have hc3 : kummerChar φ (c ^ 3) = 1 := by
    rw [map_pow]
    exact kummerChar_cube_eq_one hφ3 hc
  rw [hres, map_mul, hc3, one_mul]

/-! ## `MonicLt3` 上的和 = `A_0 + A_1 + A_2` -/

/-- `MonicLt3` 上的结式和等于 `A_0 + A_1 + A_2`（一般 `D`）。 -/
theorem sum_MonicLt3_eq_AQ_gen {D : k[X]} (hdeg : D.natDegree = 3)
    (φ : MulChar kˣ ℂ) (hφ3 : φ ^ 3 = 1) :
    (∑ g : MonicLt3 k, kummerChar φ (Polynomial.resultant D g.1.2))
      = AQ (kummerRes φ D) 0 + AQ (kummerRes φ D) 1 + AQ (kummerRes φ D) 2 := by
  classical
  rw [← Fintype.sum_equiv (sigmaMonicEquiv (k := k))
    (fun p : (Σ n : Fin 3, {g : k[X] // g ∈ monicFinsetQ (k := k) (n : ℕ)}) =>
      kummerChar φ (Polynomial.resultant D (sigmaMonicEquiv p).1.2))
    (fun g : MonicLt3 k => kummerChar φ (Polynomial.resultant D g.1.2)) (fun p => rfl)]
  rw [Fintype.sum_sigma, Fin.sum_univ_three]
  simp only [sigmaMonicEquiv_snd]
  have hAQ (n : ℕ) :
      (∑ g : {g : k[X] // g ∈ monicFinsetQ (k := k) n},
          kummerChar φ (Polynomial.resultant D g.1))
        = AQ (kummerRes φ D) n := by
    rw [AQ]
    have h1 : (∑ f ∈ monicFinsetQ (k := k) n, kummerRes φ D f)
        = ∑ f ∈ monicFinsetQ (k := k) n,
            kummerChar φ (Polynomial.resultant D f) := by
      refine Finset.sum_congr rfl (fun g _ => ?_)
      show kummerRes φ D g = kummerChar φ (Polynomial.resultant D g)
      exact kummerChar_resultant_comm_monic hdeg φ hφ3
    rw [h1]
    exact Finset.sum_coe_sort (monicFinsetQ (k := k) n)
      (fun g => kummerChar φ (Polynomial.resultant D g))
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [hAQ 0, hAQ 1, hAQ 2]

/-! ## 缩放轨道 -/

/-- 非零低次多项式的缩放轨道和（结式版）。 -/
theorem sum_scale_orbit_resultant {D : k[X]} (hdeg : D.natDegree = 3)
    (φ : MulChar kˣ ℂ) (hφ3 : φ ^ 3 = 1) :
    (∑ f : {f : Polynomial.degreeLT k 3 // f.1 ≠ 0},
        kummerChar φ (Polynomial.resultant D f.1.1))
      = (Fintype.card k - 1 : ℂ) *
          ∑ g : MonicLt3 k, kummerChar φ (Polynomial.resultant D g.1.2) := by
  classical
  rw [Fintype.sum_equiv (scaleEquiv (k := k)).symm
    (fun f : {f : Polynomial.degreeLT k 3 // f.1 ≠ 0} =>
      kummerChar φ (Polynomial.resultant D f.1.1))
    (fun p : kˣ × MonicLt3 k =>
      kummerChar φ (Polynomial.resultant D (scaleEquiv p).1.1))
    (fun f => by rw [Equiv.apply_symm_apply])]
  have hterm : ∀ p : kˣ × MonicLt3 k,
      kummerChar φ (Polynomial.resultant D (scaleEquiv p).1.1)
        = kummerChar φ (Polynomial.resultant D p.2.1.2) := by
    rintro ⟨c, g⟩
    change kummerChar φ (Polynomial.resultant D (Polynomial.C (c : k) * g.1.2))
      = kummerChar φ (Polynomial.resultant D g.1.2)
    exact kummerChar_resultant_scale hdeg φ hφ3 c.ne_zero g.1.2
  rw [Finset.sum_congr rfl (fun p _ => hterm p)]
  rw [Fintype.sum_prod_type]
  change (∑ x : kˣ, ∑ y : MonicLt3 k,
      kummerChar φ (Polynomial.resultant D y.1.2))
    = (Fintype.card k - 1 : ℂ) * ∑ g : MonicLt3 k,
        kummerChar φ (Polynomial.resultant D g.1.2)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  rw [Fintype.card_units]
  have hpos : 1 ≤ Fintype.card k := Fintype.card_pos
  rw [Nat.cast_sub hpos]
  norm_num

/-! ## 主定理：`A_0 + A_1 + A_2 = 0` -/

/-- **由外层结式和为零得 `A_0 + A_1 + A_2 = 0`**（一般首一三次 `D`）。 -/
theorem AQ_zero_add_one_add_two_of_sum_zero {D : k[X]}
    (hdeg : D.natDegree = 3) (φ : MulChar kˣ ℂ) (hφ3 : φ ^ 3 = 1)
    (hS : (∑ r : Polynomial.degreeLT k 3,
        kummerChar φ (Polynomial.resultant D r.1)) = 0) :
    AQ (kummerRes φ D) 0 + AQ (kummerRes φ D) 1 + AQ (kummerRes φ D) 2 = 0 := by
  classical
  have hsplit : (∑ r : Polynomial.degreeLT k 3,
        kummerChar φ (Polynomial.resultant D r.1))
      = kummerChar φ (Polynomial.resultant D (0 : k[X]))
        + ∑ f : {f : Polynomial.degreeLT k 3 // f.1 ≠ 0},
            kummerChar φ (Polynomial.resultant D f.1.1) := by
    rw [← Finset.sum_erase_add (Finset.univ)
      (fun r : Polynomial.degreeLT k 3 =>
        kummerChar φ (Polynomial.resultant D r.1)) (Finset.mem_univ 0)]
    rw [add_comm]
    congr 1
    exact Finset.sum_subtype (Finset.univ.erase (0 : Polynomial.degreeLT k 3))
      (fun f => by simp) _
  have hzero : kummerChar φ (Polynomial.resultant D (0 : k[X])) = 0 := by
    have h0 : Polynomial.resultant D (0 : k[X]) = 0 := by
      rw [show Polynomial.resultant D 0 = Polynomial.resultant D 0 D.natDegree 0 from rfl,
        Polynomial.resultant_zero_right, hdeg]
      simp
    rw [h0, kummerChar_zero]
  have horbit := sum_scale_orbit_resultant hdeg φ hφ3
  have hM := sum_MonicLt3_eq_AQ_gen hdeg φ hφ3
  have hq : (Fintype.card k - 1 : ℂ) ≠ 0 := by
    have h2 : 1 < Fintype.card k := Fintype.one_lt_card
    have hcast : ((Fintype.card k - 1 : ℕ) : ℂ) = (Fintype.card k : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card k)]
      norm_num
    rw [← hcast]
    exact_mod_cast (by omega : (Fintype.card k - 1 : ℕ) ≠ 0)
  have hmul : (Fintype.card k - 1 : ℂ) *
      (AQ (kummerRes φ D) 0 + AQ (kummerRes φ D) 1 + AQ (kummerRes φ D) 2) = 0 := by
    calc (Fintype.card k - 1 : ℂ) *
          (AQ (kummerRes φ D) 0 + AQ (kummerRes φ D) 1 + AQ (kummerRes φ D) 2)
        = (Fintype.card k - 1 : ℂ) *
            ∑ g : MonicLt3 k, kummerChar φ (Polynomial.resultant D g.1.2) := by rw [hM]
      _ = ∑ f : {f : Polynomial.degreeLT k 3 // f.1 ≠ 0},
            kummerChar φ (Polynomial.resultant D f.1.1) := by rw [← horbit]
      _ = 0 := by
            have h := hsplit
            rw [hS, hzero, zero_add] at h
            exact h.symm
  exact (mul_eq_zero.mp hmul).resolve_left hq

/-- **不可约三次的 `A_0 + A_1 + A_2 = 0`**（S5d-1 提供 `S = 0`）。 -/
theorem AQ_zero_add_one_add_two_cubic_irreducible {p : ℕ} [Fact p.Prime] [CharP k p]
    {D : k[X]} (hD : D.Monic) (hirr : Irreducible D) (hdeg : D.natDegree = 3)
    (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1) (hφ3 : φ ^ 3 = 1) :
    AQ (kummerRes φ D) 0 + AQ (kummerRes φ D) 1 + AQ (kummerRes φ D) 2 = 0 :=
  AQ_zero_add_one_add_two_of_sum_zero hdeg φ hφ3
    (sum_degreeLT_resultant_cubic_eq_zero_of_irreducible hD hirr hdeg φ hφ1)

end Kummer
end FormalDerivativeRiemann
