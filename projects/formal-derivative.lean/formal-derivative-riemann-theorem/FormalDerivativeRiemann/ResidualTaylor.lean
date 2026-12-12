import FormalDerivativeRiemann.ResidualFiber
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# 沿第二投影变动的形式展开

底域沿参数变动。可分性使原始元的导数在每条泛分支上可逆，
在参数进完备的幂级数环中提升简单根，并用幂基延拓为整个函数域上的同态。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open Polynomial
open scoped Classical RatFunc nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {k K R : Type*} [Field k] [Field K] [Algebra k K] [CommRing R] [Algebra k R]

/-- 形式导数的非零值在任意泛分支中都映为单位，即便目标环有零因子。 -/
theorem branch_derivative_isUnit [Algebra.IsSeparable k K] (b : PowerBasis k K)
    (ρ : K →ₐ[k] R) :
    IsUnit (aeval (ρ b.gen) (derivative (minpoly k b.gen))) := by
  have h := residualFactor_eval_ne_zero b
  rw [residualFactor_eval, fiberPolynomial, derivative_map, eval_map_algebraMap] at h
  have hd := (isUnit_iff_ne_zero.mpr h).map ρ
  rw [← aeval_algHom_apply] at hd
  exact hd

/-- 底域同态的常数项为原结构映射时，逐系数变动后仍可提升整条分支。 -/
theorem exists_branch_taylor [Algebra.IsSeparable k K] (b : PowerBasis k K)
    (ρ : K →ₐ[k] R) (τ : k →+* PowerSeries R)
    (hτ : PowerSeries.constantCoeff.comp τ = algebraMap k R) :
    ∃ σ : K →+* PowerSeries R, σ.comp (algebraMap k K) = τ ∧
      PowerSeries.constantCoeff.comp σ = ρ.toRingHom := by
  let I : Ideal (PowerSeries R) := Ideal.span {PowerSeries.X}
  let a₀ : PowerSeries R := PowerSeries.C (ρ b.gen)
  let p := minpoly k b.gen
  have he (f : k[X]) :
      PowerSeries.constantCoeff ((f.map τ).eval a₀) = aeval (ρ b.gen) f := by
    rw [eval_map, hom_eval₂, hτ, aeval_def]
    simp [a₀]
  have hroot : (p.map τ).eval a₀ ∈ I := by
    rw [show I = Ideal.span {PowerSeries.X} from rfl, Ideal.mem_span_singleton,
      PowerSeries.X_dvd_iff, he]
    unfold p
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hunit : IsUnit ((derivative (p.map τ)).eval a₀) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, derivative_map, he]
    exact branch_derivative_isUnit b ρ
  have hmonic : (p.map τ).Monic := (minpoly.monic b.isIntegral_gen).map τ
  obtain ⟨a, ha, ha₀⟩ := HenselianRing.is_henselian (I := I) (p.map τ) hmonic a₀ hroot
    (hunit.map (Ideal.Quotient.mk I))
  rw [show I = Ideal.span {PowerSeries.X} from rfl, Ideal.mem_span_singleton,
    PowerSeries.X_dvd_iff, map_sub, sub_eq_zero] at ha₀
  let _ : Algebra k (PowerSeries R) := τ.toAlgebra
  have hma : aeval a (minpoly k b.gen) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact ha
  let σ := b.lift a hma
  let π : PowerSeries R →ₐ[k] R :=
    { PowerSeries.constantCoeff with commutes' := fun x => DFunLike.congr_fun hτ x }
  have hπ : π.comp σ = ρ := by
    apply b.algHom_ext
    rw [AlgHom.comp_apply, show σ = b.lift a hma from rfl, b.lift_gen]
    change PowerSeries.constantCoeff a = _
    rw [ha₀]
    simp [a₀]
  refine ⟨σ.toRingHom, RingHom.ext (fun x => σ.commutes x), ?_⟩
  exact RingHom.ext fun x => DFunLike.congr_fun hπ x

section Shift

variable {F : Type*} [Field F]

/-- 有理函数沿 X ↦ X+Z 变动；常数项使所有非零分母成为单位。 -/
theorem exists_ratFunc_taylor (ρ : F⟮X⟯ →+* R) :
    ∃ τ : F⟮X⟯ →+* PowerSeries R, PowerSeries.constantCoeff.comp τ = ρ ∧
      τ RatFunc.X = PowerSeries.C (ρ RatFunc.X) + PowerSeries.X ∧
      ∀ c : F, τ (RatFunc.C c) = PowerSeries.C (ρ (RatFunc.C c)) := by
  let ι : F[X] →+* F⟮X⟯ := algebraMap F[X] F⟮X⟯
  let g := (PowerSeries.C : R →+* PowerSeries R).comp (ρ.comp RatFunc.C)
  let u := PowerSeries.C (ρ RatFunc.X) + PowerSeries.X
  let θ : F[X] →+* PowerSeries R := eval₂RingHom g u
  have hC (c : F) : θ (C c) = PowerSeries.C (ρ (RatFunc.C c)) := by
    simp [θ, g]
  have hX : θ X = u := by simp [θ]
  have hθ : PowerSeries.constantCoeff.comp θ = ρ.comp ι := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, hC, PowerSeries.constantCoeff_C, ι, RatFunc.algebraMap_C]
    · simp [hX, u, ι, RatFunc.algebraMap_X]
  have hunit (y : F[X]⁰) : IsUnit (θ y.val) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit ((PowerSeries.constantCoeff.comp θ) y.val)
    rw [hθ]
    exact (IsLocalization.map_units F⟮X⟯ y).map ρ
  let τ : F⟮X⟯ →+* PowerSeries R := IsLocalization.lift (g := θ) hunit
  have hτ (p : F[X]) : τ (ι p) = θ p := IsLocalization.lift_eq hunit _
  refine ⟨τ, ?_, ?_, ?_⟩
  · apply IsLocalization.ringHom_ext F[X]⁰
    apply RingHom.ext
    intro p
    change PowerSeries.constantCoeff (τ (ι p)) = ρ (ι p)
    rw [hτ]
    exact DFunLike.congr_fun hθ p
  · rw [← RatFunc.algebraMap_X]
    exact (hτ X).trans hX
  · intro c
    exact (show τ (RatFunc.C c) = θ (C c) by rw [← RatFunc.algebraMap_C]; exact hτ _).trans (hC c)

end Shift

/-- 将幂基原始元送到剩余因子的通用根。这是第二因子的实际 k 代数同态。 -/
theorem exists_residual_branch (b : PowerBasis k K) :
    ∃ ρ : K →ₐ[k] ResidualFiber b, ρ b.gen = AdjoinRoot.root (residualFactor b) := by
  have hz : aeval (AdjoinRoot.root (residualFactor b)) (minpoly k b.gen) = 0 := by
    rw [← aeval_map_algebraMap K, AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_eq_zero.mpr (show residualFactor b ∣ fiberPolynomial b by
      rw [← fiber_factorization]; exact dvd_mul_left _ _)
  exact ⟨b.lift _ hz, b.lift_gen _ hz⟩

section Projection

variable {F L S : Type*} [Field F] [Field L] [Algebra F⟮X⟯ L]
  [Algebra.IsSeparable F⟮X⟯ L] [CommRing S] [Algebra F⟮X⟯ S]

/-- 沿 X+Z 变动任意泛分支，常数不动，Z=0 恢复原分支。 -/
theorem exists_projection_taylor (b : PowerBasis F⟮X⟯ L) (ρ : L →ₐ[F⟮X⟯] S) :
    ∃ σ : L →+* PowerSeries S, PowerSeries.constantCoeff.comp σ = ρ.toRingHom ∧
      σ (algebraMap F⟮X⟯ L RatFunc.X) =
        PowerSeries.C (algebraMap F⟮X⟯ S RatFunc.X) + PowerSeries.X ∧
      ∀ c : F, σ (algebraMap F⟮X⟯ L (RatFunc.C c)) =
        PowerSeries.C (algebraMap F⟮X⟯ S (RatFunc.C c)) := by
  obtain ⟨τ, hτ, hx, hc⟩ := exists_ratFunc_taylor (algebraMap F⟮X⟯ S)
  obtain ⟨σ, he, hσ⟩ := exists_branch_taylor b ρ τ hτ
  refine ⟨σ, hσ, ?_, ?_⟩
  · exact (DFunLike.congr_fun he RatFunc.X).trans hx
  · exact fun c => (DFunLike.congr_fun he (RatFunc.C c)).trans (hc c)

/-- 剩余代数上的全阶展开，第二坐标的原始元在零阶是剩余因子的通用根。 -/
theorem exists_residual_taylor (b : PowerBasis F⟮X⟯ L) :
    ∃ σ : L →+* PowerSeries (ResidualFiber b),
      PowerSeries.constantCoeff (σ b.gen) = AdjoinRoot.root (residualFactor b) ∧
      σ (algebraMap F⟮X⟯ L RatFunc.X) =
        PowerSeries.C (algebraMap F⟮X⟯ (ResidualFiber b) RatFunc.X) + PowerSeries.X ∧
      ∀ c : F, σ (algebraMap F⟮X⟯ L (RatFunc.C c)) =
        PowerSeries.C (algebraMap F⟮X⟯ (ResidualFiber b) (RatFunc.C c)) := by
  obtain ⟨ρ, hρ⟩ := exists_residual_branch b
  obtain ⟨σ, hσ, hx, hc⟩ := exists_projection_taylor b ρ
  exact ⟨σ, (DFunLike.congr_fun hσ b.gen).trans hρ, hx, hc⟩

end Projection

/-- 第二坐标的最小多项式与底域参数一同变动；所有阶上仍是零关系。 -/
theorem taylor_minpoly_eq_zero (b : PowerBasis k K) (σ : K →+* PowerSeries R) :
    ((minpoly k b.gen).map (σ.comp (algebraMap k K))).eval (σ b.gen) = 0 := by
  rw [eval_map, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

/-- 展开系数是 Hasse 型的逐阶读数，无需除以阶乘。 -/
theorem taylor_coeff_mul (σ : K →+* PowerSeries R) (x y : K) (n : ℕ) :
    PowerSeries.coeff n (σ (x*y)) =
      ∑ a ∈ Finset.antidiagonal n,
        PowerSeries.coeff a.1 (σ x) * PowerSeries.coeff a.2 (σ y) := by
  rw [map_mul, PowerSeries.coeff_mul]

end FormalDerivativeRiemann.GeneralFunctionField
