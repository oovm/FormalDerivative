import FormalDerivativeRiemann.ProjectionBothBranches

/-!
# 局部截断展开与 Frobenius 图限制的消失阶
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset PowerSeries
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {F K} {P : Place F K} {a b : ℤ} {x y : K} {m : ℕ}

theorem orderAtLeast.weaken (h : orderAtLeast F K P a x) (hle : b ≤ a) :
    orderAtLeast F K P b x := h.imp_right (hle.trans ·)

theorem orderAtLeast.neg (h : orderAtLeast F K P a x) :
    orderAtLeast F K P a (-x) := by
  simpa using h.sign (-1)

theorem orderAtLeast.sub (h : orderAtLeast F K P a x) (h' : orderAtLeast F K P a y) :
    orderAtLeast F K P a (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem orderAtLeast.pow (h : orderAtLeast F K P a x) (n : ℕ) :
    orderAtLeast F K P (n*a) (x^n) := by
  induction n with
  | zero =>
    have h1 := trueDivisorFinsupp_const F K (one_ne_zero : (1 : F) ≠ 0)
    rw [map_one] at h1
    right
    simp [h1]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

/-- 取前 m 个系数。只用有限和，不代入未经收敛验证的无穷级数。 -/
noncomputable def jetValue (z : K) (m : ℕ) (u : PowerSeries K) : K :=
  ∑ j ∈ range m, coeff j u * z^j

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra K R]

/-- 允许每一阶有不同的 K 线性读数。剩余代数可先用坐标再做局部组合。 -/
theorem jet_pairing_vanishes (a : ι → K) (u : ι → PowerSeries R)
    (L : ℕ → R →ₗ[K] K)
    (hv : ∀ j < m, ∑ i, a i • coeff j (u i) = 0) :
    ∑ i, a i * (∑ j ∈ range m, L j (coeff j (u i))) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  have h := congrArg (L j) (hv j (mem_range.mp hj))
  simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using h

/-- 同一组系数的局部误差只扣一次 A(P)，与项数无关。 -/
theorem graph_order_of_jet_approx {A : Place F K →₀ ℤ} (a : ι → K) (u : ι → PowerSeries R)
    (v : ι → K) (L : ℕ → R →ₗ[K] K)
    (ha : ∀ i, a i ∈ trueRiemannRochSpace F K A)
    (hv : ∀ j < m, ∑ i, a i • coeff j (u i) = 0)
    (herr : ∀ i, orderAtLeast F K P m (v i - ∑ j ∈ range m, L j (coeff j (u i)))) :
    orderAtLeast F K P ((m : ℤ) - A P) (∑ i, a i * v i) := by
  let t := fun i => ∑ j ∈ range m, L j (coeff j (u i))
  have h0 : ∑ i, a i * t i = 0 := jet_pairing_vanishes a u L hv
  have h : ∑ i, a i * (v i - t i) = ∑ i, a i * v i := by
    simp only [mul_sub, sum_sub_distrib, h0, sub_zero]
  rw [← h]
  apply orderAtLeast.sum
  intro i _
  have h₁ : orderAtLeast F K P (-(A P)) (a i) := by
    by_cases hi : a i = 0
    · exact Or.inl hi
    have h₂ := (mem_trueRiemannRochSpace_iff F K hi).mp (ha i) P
    right
    omega
  exact (h₁.mul (herr i)).weaken (by omega)

/-- 对角线的局部参数取 z，允许第一因子有极点。 -/
theorem diagonal_graph_order_of_jet_approx {A : Place F K →₀ ℤ}
    (a : ι → K) (u : ι → PowerSeries K) (v : ι → K) (z : K)
    (ha : ∀ i, a i ∈ trueRiemannRochSpace F K A)
    (hv : ∀ j < m, ∑ i, a i • coeff j (u i) = 0)
    (herr : ∀ i, orderAtLeast F K P m (v i - jetValue z m (u i))) :
    orderAtLeast F K P ((m : ℤ) - A P) (∑ i, a i * v i) := by
  let L : ℕ → K →ₗ[K] K := fun j => LinearMap.mulRight K (z^j)
  exact graph_order_of_jet_approx a u v L ha hv herr

end FormalDerivativeRiemann.GeneralFunctionField
