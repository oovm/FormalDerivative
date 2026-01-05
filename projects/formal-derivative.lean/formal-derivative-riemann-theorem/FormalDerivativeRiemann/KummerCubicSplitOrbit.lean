import FormalDerivativeRiemann.KummerCubicSplitVandermonde

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `r = 3`、`m = 3` 的缩放轨道分解（逻辑块 S5b）

非零低次多项式按首项系数唯一写成 `λ·g`（`λ ∈ k*`，`g` 首一且 `deg g < 3`）。
本文件建立 `scaleEquiv`，并用缩放不变性把 S5a 的零和化为

`(q−1)·(A_0 + A_1 + A_2) = 0`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- 首一低次多项式的非依赖表示：`(n, g)` 且 `g ∈ monicFinsetQ n`。 -/
noncomputable abbrev MonicLt3 (k : Type*) [Field k] [Fintype k] [DecidableEq k] : Type _ :=
  {p : Fin 3 × k[X] // p.2 ∈ monicFinsetQ (k := k) (p.1 : ℕ)}

/-- `monicFinsetQ n` 的子类型是有限的。 -/
noncomputable instance monicFinsetQSubtypeFintype (n : ℕ) :
    Fintype {g : k[X] // g ∈ monicFinsetQ (k := k) n} :=
  Fintype.ofFinset (s := monicFinsetQ (k := k) n) (fun (_ : k[X]) => Iff.rfl)

/-- sigma 型与 `(n, g)` 对型等价。 -/
noncomputable def sigmaMonicEquiv :
    (Σ n : Fin 3, {g : k[X] // g ∈ monicFinsetQ (k := k) (n : ℕ)}) ≃ MonicLt3 k where
  toFun p := ⟨(p.1, p.2.1), p.2.2⟩
  invFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  left_inv p := by rfl
  right_inv p := by rfl

/-- `MonicLt3` 的 Fintype 由 sigma 型传送。 -/
noncomputable instance : Fintype (MonicLt3 k) :=
  Fintype.ofEquiv _ sigmaMonicEquiv

theorem MonicLt3_monic_natDegree (g : MonicLt3 k) :
    g.1.2.Monic ∧ g.1.2.natDegree = (g.1.1 : ℕ) :=
  mem_monicFinsetQ.mp g.2

/-- 缩放映射：`(λ, g) ↦ λ·g`。 -/
noncomputable def scaleMap (p : kˣ × MonicLt3 k) :
    {f : Polynomial.degreeLT k 3 // f.1 ≠ 0} :=
  ⟨⟨C (p.1 : k) * p.2.1.2, by
    rw [mem_degreeLT]
    have hg := MonicLt3_monic_natDegree p.2
    have hc0 : (p.1 : k) ≠ 0 := p.1.ne_zero
    rw [Polynomial.degree_C_mul hc0]
    exact (Polynomial.natDegree_lt_iff_degree_lt hg.1.ne_zero).mp (by
      rw [hg.2]; exact p.2.1.1.isLt)⟩,
    by
    have hg := MonicLt3_monic_natDegree p.2
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr p.1.ne_zero) hg.1.ne_zero⟩

theorem scaleMap_injective : Function.Injective (scaleMap (k := k)) := by
  rintro ⟨c, g⟩ ⟨c', g'⟩ h
  have hpoly : C (c : k) * g.1.2 = C (c' : k) * g'.1.2 := by
    have h1 : (scaleMap (c, g)).1 = (scaleMap (c', g')).1 := congrArg Subtype.val h
    have h2 : (scaleMap (c, g)).1.1 = (scaleMap (c', g')).1.1 := congrArg Subtype.val h1
    simpa only [scaleMap] using h2
  have hc : (c : k) = (c' : k) := by
    have := congrArg Polynomial.leadingCoeff hpoly
    simpa [Polynomial.leadingCoeff_mul, (MonicLt3_monic_natDegree g).1.leadingCoeff,
      (MonicLt3_monic_natDegree g').1.leadingCoeff] using this
  have hcc : c = c' := Units.ext hc
  subst hcc
  have hg : g = g' := by
    refine Subtype.ext ?_
    refine Prod.ext ?_ ?_
    · apply Fin.ext
      have := congrArg Polynomial.natDegree hpoly
      simpa [Polynomial.natDegree_C_mul c.ne_zero, (MonicLt3_monic_natDegree g).2,
        (MonicLt3_monic_natDegree g').2] using this
    · have := congrArg (fun q => C (c : k)⁻¹ * q) hpoly
      simpa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ c.ne_zero,
        Polynomial.C_1, one_mul] using this
  subst hg
  rfl

theorem scaleMap_surjective : Function.Surjective (scaleMap (k := k)) := by
  intro f
  have hf0 : f.1.1 ≠ 0 := by simpa using f.2
  have hdeg : f.1.1.natDegree < 3 :=
    (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (mem_degreeLT.mp f.1.2)
  let c : kˣ := Units.mk0 f.1.1.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr f.2)
  let g : MonicLt3 k :=
    ⟨(⟨f.1.1.natDegree, hdeg⟩, C (f.1.1.leadingCoeff)⁻¹ * f.1.1), by
      rw [mem_monicFinsetQ]
      constructor
      · show (C (f.1.1.leadingCoeff)⁻¹ * f.1.1).leadingCoeff = 1
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr f.2)]
      · rw [Polynomial.natDegree_C_mul
          (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr f.2))]⟩
  refine ⟨(c, g), ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  dsimp only [scaleMap, c, g]
  simp only [Units.val_mk0]
  rw [← mul_assoc, ← Polynomial.C_mul,
    mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr f.2), Polynomial.C_1, one_mul]

noncomputable def scaleEquiv :
    (kˣ × MonicLt3 k) ≃ {f : Polynomial.degreeLT k 3 // f.1 ≠ 0} :=
  Equiv.ofBijective scaleMap ⟨scaleMap_injective, scaleMap_surjective⟩

/-- 缩放不变性下的轨道和。 -/
theorem sum_scale_orbit {s : Finset k} (hs : s.card = 3)
    (φ : MulChar kˣ ℂ) (hφ3 : φ ^ 3 = 1) :
    (∑ f : {f : Polynomial.degreeLT k 3 // f.1 ≠ 0},
        kummerChar φ (∏ a ∈ s, f.1.1.eval a))
      = (Fintype.card k - 1 : ℂ) *
          ∑ g : MonicLt3 k, kummerChar φ (∏ a ∈ s, g.1.2.eval a) := by
  classical
  rw [Fintype.sum_equiv (scaleEquiv (k := k)).symm
    (fun f : {f : Polynomial.degreeLT k 3 // f.1 ≠ 0} =>
      kummerChar φ (∏ a ∈ s, f.1.1.eval a))
    (fun p : kˣ × MonicLt3 k =>
      kummerChar φ (∏ a ∈ s, (scaleEquiv p).1.1.eval a)) (fun f => by simp)]
  have hterm : ∀ p : kˣ × MonicLt3 k,
      kummerChar φ (∏ a ∈ s, (scaleEquiv p).1.1.eval a)
        = kummerChar φ (∏ a ∈ s, p.2.1.2.eval a) := by
    rintro ⟨c, g⟩
    change kummerChar φ (∏ a ∈ s, (C (c : k) * g.1.2).eval a)
      = kummerChar φ (∏ a ∈ s, g.1.2.eval a)
    simp only [eval_mul, eval_C]
    exact kummerChar_scale_prod_finset hs φ hφ3 c.ne_zero (fun a => g.1.2.eval a)
  rw [Finset.sum_congr rfl (fun p _ => hterm p)]
  rw [Fintype.sum_prod_type]
  change (∑ x : kˣ, ∑ y : MonicLt3 k,
      kummerChar φ (∏ a ∈ s, y.1.2.eval a))
    = (Fintype.card k - 1 : ℂ) * ∑ g : MonicLt3 k,
        kummerChar φ (∏ a ∈ s, g.1.2.eval a)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  -- `#kˣ = #k − 1`
  rw [Fintype.card_units]
  have hpos : 1 ≤ Fintype.card k := Fintype.card_pos
  rw [Nat.cast_sub hpos]
  norm_num

end Kummer
end FormalDerivativeRiemann
