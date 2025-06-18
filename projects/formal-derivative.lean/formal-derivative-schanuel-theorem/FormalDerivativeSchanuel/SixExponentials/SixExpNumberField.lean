import FormalDerivativeSchanuel.SixExponentials.SixExpContradiction
import Mathlib.RingTheory.Algebraic.Denominator
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# 六指数定理：数域数据的整性传递

第三十八个逻辑块：把复数子域 `E ⊆ ℂ` 上的整性判定搬进 `E` 内部。

`IsIntegral ℤ x`（`x : E`）与 `IsIntegral ℤ ((x : ℂ))` 等价。正向由
`IsIntegral.map` 给出；反向需要把包含映射 `E → ℂ` 看成 `ℤ`-代数同态
`intVal`，再用 `isIntegral_algHom_iff`。
-/

open Polynomial

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 子域到复数的包含映射，作为 `ℤ`-代数同态。 -/
noncomputable def intVal (E : IntermediateField ℚ ℂ) : E →ₐ[ℤ] ℂ where
  toFun x := (x : ℂ)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    show ((algebraMap ℤ E r : E) : ℂ) = algebraMap ℤ ℂ r
    push_cast
    rfl

/-- 整性可以沿 `E ↪ ℂ` 反向传递。 -/
theorem isIntegral_int_of_coe {E : IntermediateField ℚ ℂ} {x : E}
    (h : IsIntegral ℤ ((x : ℂ))) : IsIntegral ℤ x := by
  have h' : IsIntegral ℤ ((intVal E) x) := h
  exact (isIntegral_algHom_iff (intVal E) (fun _ _ hab => Subtype.ext hab)).mp h'

/-- 复数在 `ℚ` 上代数蕴含在 `ℤ` 上代数（`ℚ` 是 `ℤ` 的分式域）。 -/
theorem isAlgebraic_int_of_rat {α : ℂ} (h : IsAlgebraic ℚ α) : IsAlgebraic ℤ α :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr h

set_option maxHeartbeats 1000000 in
/-- 反设六个指数值全代数会导出矛盾。

构造 `E = ℚ⟮αᵢⱼ⟯`、清分母因子 `A = ∏ natDenominator αᵢⱼ`、代数整数
`βᵢⱼ = A·αᵢⱼ` 与共轭上界 `Ba`，再调用 `false_of_six_exp_data`。 -/
theorem false_of_all_algebraic {x : Fin 2 → ℝ} {y : Fin 3 → ℝ}
    (h : ∀ i j, IsAlgebraic ℚ ((Real.exp (x i * y j) : ℝ) : ℂ))
    (hx : RatIndep2 x) (hy : RatIndep3 y) : False := by
  classical
  let α : Fin 2 → Fin 3 → ℂ := fun i j => ((Real.exp (x i * y j) : ℝ) : ℂ)
  have hαalg : ∀ i j, IsAlgebraic ℚ (α i j) := h
  have hαint : ∀ i j, IsAlgebraic ℤ (α i j) := fun i j => isAlgebraic_int_of_rat (hαalg i j)
  let d : Fin 2 → Fin 3 → ℕ := fun i j => Algebra.natDenominator (α i j)
  have hdne : ∀ i j, d i j ≠ 0 := fun i j => IsAlgebraic.natDenominator_ne_zero (hαint i j)
  let A : ℕ := ∏ i : Fin 2, ∏ j : Fin 3, d i j
  have hA1 : 1 ≤ A := by
    have hne : A ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      exact hdne i j
    omega
  have hAint : ∀ i j, IsIntegral ℤ (A • α i j) := by
    intro i j
    have h1 : d i j ∣ ∏ j : Fin 3, d i j :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h2 : (∏ j : Fin 3, d i j) ∣ A :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact (Algebra.natDenominator_dvd_iff).mp (dvd_trans h1 h2)
  -- 数域 `E = ℚ⟮αᵢⱼ⟯`
  let S : Set ℂ := Set.range (fun p : Fin 2 × Fin 3 => α p.1 p.2)
  have hSfin : S.Finite := Set.finite_range _
  have hSfin' : Finite S := hSfin.to_subtype
  have hSint : ∀ z ∈ S, IsIntegral ℚ z := by
    rintro z ⟨p, rfl⟩
    exact (hαalg p.1 p.2).isIntegral
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  haveI : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin hSint
  haveI : NumberField E := ⟨⟩
  have hαmem : ∀ i j, α i j ∈ E := fun i j =>
    IntermediateField.subset_adjoin ℚ S (Set.mem_range_self (i, j))
  let αE : Fin 2 → Fin 3 → E := fun i j => ⟨α i j, hαmem i j⟩
  have hAin : (A : ℂ) ∈ E := by
    have h' : algebraMap ℚ ℂ (((A : ℕ)) : ℚ) ∈ E := E.algebraMap_mem _
    simpa using h'
  let β : Fin 2 → Fin 3 → E := fun i j => ⟨(A : ℂ) * α i j, mul_mem hAin (hαmem i j)⟩
  have hβint : ∀ i j, IsIntegral ℤ (β i j) := by
    intro i j
    apply isIntegral_int_of_coe
    show IsIntegral ℤ ((A : ℂ) * α i j)
    simpa [nsmul_eq_mul] using hAint i j
  -- 共轭上界
  let Ba : ℝ := 1 + ∑ q : (E →ₐ[ℚ] ℂ) × Fin 2 × Fin 3, ‖q.1 (αE q.2.1 q.2.2)‖
  have hBa1 : 1 ≤ Ba := by
    have h0 : (0 : ℝ) ≤ ∑ q : (E →ₐ[ℚ] ℂ) × Fin 2 × Fin 3, ‖q.1 (αE q.2.1 q.2.2)‖ :=
      Finset.sum_nonneg (fun q _ => norm_nonneg _)
    simp only [Ba]
    linarith
  have hβnorm : ∀ σ : E →ₐ[ℚ] ℂ, σ ≠ E.val → ∀ i j, ‖σ (β i j)‖ ≤ (A : ℝ) * Ba := by
    intro σ _ i j
    have hbase : σ (β i j) = (A : ℂ) * σ (αE i j) := by
      have hsplit : (β i j : E) = algebraMap ℚ E ((A : ℕ) : ℚ) * αE i j := by
        apply Subtype.ext
        simp [β, αE]
      rw [hsplit, map_mul, AlgHom.commutes]
      norm_num
    rw [hbase, norm_mul, Complex.norm_natCast]
    have hle : ‖σ (αE i j)‖ ≤ Ba := by
      have hsingle : ‖σ (αE i j)‖ ≤
          ∑ q : (E →ₐ[ℚ] ℂ) × Fin 2 × Fin 3, ‖q.1 (αE q.2.1 q.2.2)‖ :=
        Finset.single_le_sum
          (f := fun q : (E →ₐ[ℚ] ℂ) × Fin 2 × Fin 3 => ‖q.1 (αE q.2.1 q.2.2)‖)
          (fun q _ => norm_nonneg _) (Finset.mem_univ (σ, i, j))
      simp only [Ba]
      linarith
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  exact false_of_six_exp_data (E := E) E.val A (x := x) (y := y) (Ba := Ba)
    (fun i j => by
      show E.val (β i j) = (A : ℂ) * ((Real.exp (x i * y j) : ℝ) : ℂ)
      simp [β, α])
    hβint hA1 hBa1 hβnorm hx hy

/-- **实六指数定理**：若 `x₁,x₂` 与 `y₁,y₂,y₃` 各自在 `ℚ` 上线性无关，
则六个 `exp(xᵢyⱼ)` 中至少一个超越。 -/
theorem six_exponentials {x : Fin 2 → ℝ} {y : Fin 3 → ℝ}
    (hx : RatIndep2 x) (hy : RatIndep3 y) :
    ∃ i j, Transcendental ℚ (Real.exp (x i * y j)) := by
  by_contra h
  push_neg at h
  refine false_of_all_algebraic (fun i j => ?_) hx hy
  exact (Classical.not_not.mp (h i j)).algebraMap

end SixExponentials
end FormalDerivativeSchanuel
