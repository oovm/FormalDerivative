import FormalDerivativeElementary.FunctionField.ResidueFinite
import FormalDerivative.Algebra.FunctionFieldComplete

/-!
# Riemann 不等式 `dim_F L(D) ≤ deg D + 1`

设 `K / F` 是函数域，`D` 是完整位置集 `Place F K` 上的除子，且 `D` 逐点非负。
本文件证明 Riemann 不等式（无冗余正系数情形）

`dim_F L(D) ≤ deg D + 1`，

其中次数使用 `trueDegreeOf`（按 `truePlaceDegree` 加权，已消除两张图表的双计数）。

证明对 `(trueDegreeOf D).toNat` 做强归纳：

* `D = 0` 时由 `hconst : dim_F L(0) = 1` 直接得到；
* `D ≠ 0` 时取 `P` 使 `D P > 0`，由 `hred` 知 `truePlaceDegree P ≠ 0`（故为正），
  令 `D' = D − P`。归纳假设给出 `dim_F L(D') ≤ (deg D').toNat + 1`，
  Riemann–Roch 的 `codim` 步给出 `dim_F (L(D)/L(D')) ≤ placeDegreeFull P`，
  而 `placeDegreeFull P = (truePlaceDegree P).toNat`，维数拼接即得结论。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
set_option linter.style.haveILetI false

/-! ## 辅助引理 -/

/-- 真实权重为正时，`placeDegreeFull` 就是它的自然数截断。 -/
theorem placeDegreeFull_eq_toNat_truePlaceDegree {P : Place F K}
    (hP : 0 < truePlaceDegree F K P) :
    placeDegreeFull F K P = (truePlaceDegree F K P).toNat := by
  rcases P with P | P
  · rw [placeDegreeFull_inl, truePlaceDegree_inl, Int.toNat_natCast]
  · rw [placeDegreeFull_inr, truePlaceDegree_inr]
    split_ifs with h
    · rw [Int.toNat_natCast]
    · exfalso
      simp [truePlaceDegree_inr, h] at hP

/-- 单个位置处真实次数的计算。 -/
theorem trueDegreeOf_single (P : Place F K) (c : ℤ) :
    trueDegreeOf F K (Finsupp.single P c) = c * truePlaceDegree F K P := by
  rw [trueDegreeOf, Finsupp.sum_single_index (by ring)]

/-! ## Riemann 不等式 -/

/-- **Riemann 不等式**：对逐点非负、且只在正真实权重处可能取正的除子 `D`，
`dim_F L(D) ≤ deg D + 1`。 -/
theorem riemannInequality
    (hconst : Module.finrank F ↥(riemannRochSpace F K 0) = 1)
    (D : Place F K →₀ ℤ)
    [FiniteDimensional F ↥(riemannRochSpace F K D)]
    (hD : ∀ P, 0 ≤ D P)
    (hred : ∀ P, truePlaceDegree F K P = 0 → D P ≤ 0) :
    Module.finrank F ↥(riemannRochSpace F K D) ≤ (trueDegreeOf F K D).toNat + 1 := by
  classical
  have key : ∀ n : ℕ, ∀ (D : Place F K →₀ ℤ),
      (trueDegreeOf F K D).toNat = n →
      (∀ P, 0 ≤ D P) →
      (∀ P, truePlaceDegree F K P = 0 → D P ≤ 0) →
      ∀ [FiniteDimensional F ↥(riemannRochSpace F K D)],
      Module.finrank F ↥(riemannRochSpace F K D) ≤ n + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro D hdeg hD hred inst
      rw [← hdeg]
      by_cases hD0 : D = 0
      · subst hD0
        rw [trueDegreeOf_zero, hconst]
        simp
      · -- 存在 `P` 使 `D P > 0`。
        have hpos : ∃ P : Place F K, 0 < D P := by
          by_contra h
          apply hD0
          ext P
          exact le_antisymm (not_lt.mp (not_exists.mp h P)) (hD P)
        obtain ⟨P, hP⟩ := hpos
        -- `P` 的真实权重为正。
        have he : 0 < truePlaceDegree F K P := by
          rcases lt_or_eq_of_le (truePlaceDegree_nonneg F K P) with h | h
          · exact h
          · exact absurd (hred P h.symm) (not_le.mpr hP)
        have he_nonneg : 0 ≤ truePlaceDegree F K P := le_of_lt he
        -- 新的除子 `D' = D − P`。
        have hD' : ∀ Q : Place F K, 0 ≤ (D - Finsupp.single P (1 : ℤ) : Place F K →₀ ℤ) Q := by
          intro Q
          rw [Finsupp.sub_apply]
          by_cases hQ : Q = P
          · subst hQ
            rw [Finsupp.single_eq_same]
            linarith
          · rw [Finsupp.single_eq_of_ne hQ, sub_zero]
            exact hD Q
        have hred' : ∀ Q : Place F K, truePlaceDegree F K Q = 0 →
            (D - Finsupp.single P (1 : ℤ) : Place F K →₀ ℤ) Q ≤ 0 := by
          intro Q hQ
          rw [Finsupp.sub_apply]
          by_cases hQP : Q = P
          · subst hQP
            exact absurd hQ (ne_of_gt he)
          · rw [Finsupp.single_eq_of_ne hQP, sub_zero]
            exact hred Q hQ
        -- 单调性：`L(D') ≤ L(D)`，从而 `L(D')` 有限维。
        have hle : riemannRochSpace F K (D - Finsupp.single P 1) ≤ riemannRochSpace F K D :=
          riemannRochSpace_mono F K (fun Q : Place F K => by
            rw [Finsupp.sub_apply]
            by_cases hQ : Q = P
            · subst hQ; rw [Finsupp.single_eq_same]; linarith
            · rw [Finsupp.single_eq_of_ne hQ, sub_zero])
        letI : FiniteDimensional F ↥(riemannRochSpace F K (D - Finsupp.single P 1)) :=
          Submodule.finiteDimensional_of_le hle
        -- 真实次数的可加性。
        have hsingle : trueDegreeOf F K (Finsupp.single P 1) = truePlaceDegree F K P := by
          rw [trueDegreeOf_single]; ring
        have hsplit : D - Finsupp.single P 1 + Finsupp.single P 1 = D := sub_add_cancel _ _
        have hadd : trueDegreeOf F K D =
            trueDegreeOf F K (D - Finsupp.single P 1) + truePlaceDegree F K P := by
          have h1 := trueDegreeOf_add (F := F) (K := K)
            (D - Finsupp.single P 1) (Finsupp.single P 1)
          rw [hsplit, hsingle] at h1
          exact h1
        have hd'_nonneg : 0 ≤ trueDegreeOf F K (D - Finsupp.single P 1) :=
          trueDegreeOf_nonneg F K hD'
        have hdpos : 0 < trueDegreeOf F K D := by
          rw [hadd]; linarith
        have hlt : (trueDegreeOf F K (D - Finsupp.single P 1)).toNat < n := by
          rw [← hdeg]
          exact (Int.toNat_lt_toNat hdpos).mpr (by linarith)
        -- 归纳假设。
        have ihres : Module.finrank F ↥(riemannRochSpace F K (D - Finsupp.single P 1)) ≤
            (trueDegreeOf F K (D - Finsupp.single P 1)).toNat + 1 :=
          ih _ hlt (D - Finsupp.single P 1) rfl hD' hred'
        -- `codim` 步。
        have hcodim : Module.finrank F (↥(riemannRochSpace F K D) ⧸
              Submodule.comap (riemannRochSpace F K D).subtype
                (riemannRochSpace F K (D - Finsupp.single P 1)))
            ≤ (truePlaceDegree F K P).toNat :=
          (riemannRochSpace_quotient_finrank_le' (F := F) (K := K) D P hP).trans
            (le_of_eq (placeDegreeFull_eq_toNat_truePlaceDegree F K (P := P) he))
        -- 维数拼接。
        have hmap : Submodule.map (riemannRochSpace F K D).subtype
              (Submodule.comap (riemannRochSpace F K D).subtype
                (riemannRochSpace F K (D - Finsupp.single P 1)))
            = riemannRochSpace F K (D - Finsupp.single P 1) := by
          rw [Submodule.map_comap_subtype, inf_eq_right.mpr hle]
        have hcomap : Module.finrank F
              ↥(Submodule.comap (riemannRochSpace F K D).subtype
                (riemannRochSpace F K (D - Finsupp.single P 1)))
            = Module.finrank F ↥(riemannRochSpace F K (D - Finsupp.single P 1)) := by
          rw [← Submodule.finrank_map_subtype_eq (p := riemannRochSpace F K D)
            (q := Submodule.comap (riemannRochSpace F K D).subtype
              (riemannRochSpace F K (D - Finsupp.single P 1)))]
          rw [hmap]
        have hdim : Module.finrank F ↥(riemannRochSpace F K D)
            = Module.finrank F ↥(riemannRochSpace F K (D - Finsupp.single P 1))
              + Module.finrank F (↥(riemannRochSpace F K D) ⧸
                  Submodule.comap (riemannRochSpace F K D).subtype
                    (riemannRochSpace F K (D - Finsupp.single P 1))) := by
          have h := Submodule.finrank_quotient_add_finrank
            (R := F) (M := ↥(riemannRochSpace F K D))
            (Submodule.comap (riemannRochSpace F K D).subtype
              (riemannRochSpace F K (D - Finsupp.single P 1)))
          omega
        -- 合并不等式。
        calc Module.finrank F ↥(riemannRochSpace F K D)
            = Module.finrank F ↥(riemannRochSpace F K (D - Finsupp.single P 1))
              + Module.finrank F (↥(riemannRochSpace F K D) ⧸
                  Submodule.comap (riemannRochSpace F K D).subtype
                    (riemannRochSpace F K (D - Finsupp.single P 1))) := hdim
          _ ≤ ((trueDegreeOf F K (D - Finsupp.single P 1)).toNat + 1)
                + (truePlaceDegree F K P).toNat := Nat.add_le_add ihres hcodim
          _ = (trueDegreeOf F K D).toNat + 1 := by
              have htoNat : (trueDegreeOf F K D).toNat
                  = (trueDegreeOf F K (D - Finsupp.single P 1)).toNat
                    + (truePlaceDegree F K P).toNat := by
                rw [← Int.toNat_add hd'_nonneg he_nonneg, ← hadd]
              omega
  exact key _ D rfl hD hred

end

end FormalDerivative
