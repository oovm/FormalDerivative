import FormalDerivativeRiemann.ProjectionTaylorPole

/-!
# 有界次数的投影单项式族共用一份预算

X 本身的极点单列：乘上 X^k 只增加 k 个投影极点除子，与 Hasse 阶数无关。
固定族的展开系数则共用一个与 k 无关的线性误差项。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative PowerSeries Finset
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable (F) {D E : Place F K →₀ ℤ}

theorem coeff_product_section {f g : PowerSeries K} {n : ℕ}
    (hf : ∀ i ≤ n, coeff i f ∈ trueRiemannRochSpace F K D)
    (hg : ∀ i ≤ n, coeff i g ∈ trueRiemannRochSpace F K E) :
    coeff n (f*g) ∈ trueRiemannRochSpace F K (D+E) :=
  (sectionFiltration F).coeff_product_section hf hg

theorem coeff_shift_power_section {x : K} (he : 0 ≤ E)
    (hx : x ∈ trueRiemannRochSpace F K E) (k n : ℕ) :
    coeff n ((C x + X)^k) ∈ trueRiemannRochSpace F K (k • E) :=
  (sectionFiltration F).coeff_shift_power_section he hx k n

theorem uniform_family_budget {ι : Type*} [Fintype ι] (v : ι → PowerSeries K)
    (hv : ∀ i, LinearTaylorPoles F (v i)) :
    ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧ ∀ i, ∀ n : ℕ,
      coeff n (v i) ∈ trueRiemannRochSpace F K ((n+1) • D) :=
  (sectionFiltration F).uniform_family_budget v hv

theorem projection_family_budget {ι : Type*} [Fintype ι] (v : ι → K)
    (σ : K →+* PowerSeries K) (hv : ∀ i, LinearTaylorPoles F (σ (v i)))
    {x : K} (hx : σ x = C x + X) (he : 0 ≤ E) (hxe : x ∈ trueRiemannRochSpace F K E) :
    ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧ ∀ (N n : ℕ) (i : ι) (k : ℕ), k ≤ N →
      coeff n (σ (x^k * v i)) ∈ trueRiemannRochSpace F K (N • E + (n+1) • D) :=
  (sectionFiltration F).projection_family_budget v σ hv hx he hxe

/-- 任意有限可分投影的幂基族，无须假设基函数的极点界或各阶的导数界。 -/
theorem exists_powerBasis_family_budget (b : PowerBasis F⟮X⟯ K)
    (he : 0 ≤ E) (hxe : algebraMap F⟮X⟯ K RatFunc.X ∈ trueRiemannRochSpace F K E) :
    ∃ σ : K →+* PowerSeries K, (∀ a, constantCoeff (σ a) = a) ∧
      σ (algebraMap F⟮X⟯ K RatFunc.X) = C (algebraMap F⟮X⟯ K RatFunc.X) + X ∧
      (∀ c : F, σ (algebraMap F⟮X⟯ K (RatFunc.C c)) = C (algebraMap F⟮X⟯ K (RatFunc.C c))) ∧
      ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧ ∀ (N n : ℕ) (i : Fin b.dim) (k : ℕ), k ≤ N →
        coeff n (σ ((algebraMap F⟮X⟯ K RatFunc.X)^k * b.basis i)) ∈
          trueRiemannRochSpace F K (N • E + (n+1) • D) := by
  obtain ⟨σ, h0, hx, hc, ha⟩ := exists_projection_taylor_with_poles F b
  exact ⟨σ, h0, hx, hc, projection_family_budget F b.basis σ (fun i => ha _) hx he hxe⟩

end FormalDerivativeRiemann.GeneralFunctionField
