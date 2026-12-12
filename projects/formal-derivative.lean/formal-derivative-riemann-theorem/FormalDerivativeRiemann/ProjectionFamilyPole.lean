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

private theorem one_section_zero :
    (1 : K) ∈ trueRiemannRochSpace F K 0 := by
  apply (mem_trueRiemannRochSpace_iff F K one_ne_zero).mpr
  have h := trueDivisorFinsupp_const F K (one_ne_zero : (1 : F) ≠ 0)
  rw [map_one] at h
  simp [h]

/-- 展开乘积的每一项都用同一个预算，不按分解 n=i+j 的数量累加。 -/
theorem coeff_product_section {f g : PowerSeries K} {n : ℕ}
    (hf : ∀ i ≤ n, coeff i f ∈ trueRiemannRochSpace F K D)
    (hg : ∀ i ≤ n, coeff i g ∈ trueRiemannRochSpace F K E) :
    coeff n (f*g) ∈ trueRiemannRochSpace F K (D+E) := by
  rw [coeff_mul]
  apply Submodule.sum_mem
  intro a ha
  have h := mem_antidiagonal.mp ha
  simpa only [pow_one, one_smul] using
    graphTerm_mem F K (hf a.1 (by omega)) (hg a.2 (by omega)) (Q := 1) Nat.zero_lt_one

/-- 用任意事先给定的 x 的有效极点预算，保持其精确倍数。 -/
theorem coeff_shift_power_section {x : K} (he : 0 ≤ E)
    (hx : x ∈ trueRiemannRochSpace F K E) (k n : ℕ) :
    coeff n ((C x + X)^k) ∈ trueRiemannRochSpace F K (k • E) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one, zero_smul]
    split
    · exact one_section_zero F
    · exact Submodule.zero_mem _
  | succ k ih =>
    rw [pow_succ, succ_nsmul]
    apply coeff_product_section F (fun i _ => ih i)
    intro i _
    rw [map_add, coeff_C, coeff_X]
    apply Submodule.add_mem
    · split
      · exact hx
      · exact Submodule.zero_mem _
    · split
      · exact trueSection_mono F he (one_section_zero F)
      · exact Submodule.zero_mem _

theorem uniform_family_budget {ι : Type*} [Fintype ι] (v : ι → PowerSeries K)
    (hv : ∀ i, LinearTaylorPoles F (v i)) :
    ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧ ∀ i, ∀ n : ℕ,
      coeff n (v i) ∈ trueRiemannRochSpace F K ((n+1) • D) := by
  choose D hd h using hv
  refine ⟨∑ i, D i, Finset.sum_nonneg (fun i _ => hd i), fun i n => ?_⟩
  have hi : D i ≤ ∑ j, D j := Finset.single_le_sum (f := D) (fun j _ => hd j) (mem_univ i)
  exact trueSection_mono F (smul_le_smul_of_nonneg_left hi (Nat.zero_le _)) (h i n)

/-- 先固定 v 和投影极点 E，取得 D 后才选择截断次数 N 和展开阶数 n。 -/
theorem projection_family_budget {ι : Type*} [Fintype ι] (v : ι → K)
    (σ : K →+* PowerSeries K) (hv : ∀ i, LinearTaylorPoles F (σ (v i)))
    {x : K} (hx : σ x = C x + X) (he : 0 ≤ E) (hxe : x ∈ trueRiemannRochSpace F K E) :
    ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧ ∀ (N n : ℕ) (i : ι) (k : ℕ), k ≤ N →
      coeff n (σ (x^k * v i)) ∈ trueRiemannRochSpace F K (N • E + (n+1) • D) := by
  obtain ⟨D, hd, h⟩ := uniform_family_budget F (fun i => σ (v i)) hv
  refine ⟨D, hd, fun N n i k hk => ?_⟩
  rw [map_mul, map_pow, hx]
  apply coeff_product_section F
  · exact fun j _ => trueSection_mono F (nsmul_le_nsmul_left he hk)
      (coeff_shift_power_section F he hxe k j)
  · exact fun j hj => trueSection_mono F (nsmul_le_nsmul_left hd (Nat.succ_le_succ hj)) (h i j)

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
