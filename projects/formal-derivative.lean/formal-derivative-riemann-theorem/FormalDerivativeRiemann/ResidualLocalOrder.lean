import FormalDerivativeRiemann.ResidualGraphOrder

/-!
# 非对角位置的统一高阶消失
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

open Filter

variable (τ : K →+* PowerSeries K)
    (h0 : ∀ a : K, constantCoeff (τ a) = a)
    (hx : τ (algebraMap F⟮X⟯ K RatFunc.X) = C (algebraMap F⟮X⟯ K RatFunc.X) + X)
    (hc : ∀ c : F, τ (algebraMap F⟮X⟯ K (RatFunc.C c)) =
      C (algebraMap F⟮X⟯ K (RatFunc.C c)))

include h0 hx hc

/-- 对固定多项式先排除系数展开的极点，代入的局部整元可任意变化。 -/
theorem cofinite_eval_integral (g : K[X]) :
    ∀ᶠ P : Place F K in cofinite, ∀ y : K, orderAtLeast F K P 0 y →
      JetIntegral P ((g.map τ).eval (C y)) := by
  have hi : ∀ᶠ P : Place F K in cofinite, ∀ i ∈ range (g.natDegree+1),
      JetIntegral P (τ (g.coeff i)) :=
    (eventually_all_finset _).mpr fun i _ =>
      (linearTaylorPoles_projection F τ h0 hx hc (g.coeff i)).cofinite_integral
  filter_upwards [hi] with P ht
  intro y hy
  have hcoeff (i : ℕ) (hi : i ∈ range (g.natDegree+1)) :
      JetMatch P 0 1 (τ (g.coeff i)) ((RingHom.id K) (g.coeff i)) := by
    have h := ht i hi 0
    rw [coeff_zero_eq_constantCoeff, h0] at h
    exact ⟨ht i hi, h, Or.inl (by simp [jetValue, coeff_zero_eq_constantCoeff, h0])⟩
  exact (jetMatch_eval_map g τ (RingHom.id K) (by decide : 0 < 1)
    (show orderAtLeast F K P 1 0 from Or.inl rfl) hcoeff
    (jetMatch_const hy 0 (by decide : 0 < 1))).series

/-- 非对角时线性因子为单位。消去它后，同一个剩余因子在任意阶上消失。 -/
theorem cofinite_residual_root (b : PowerBasis F⟮X⟯ K) :
    ∀ᶠ P : Place F K in cofinite, ∀ r m : ℕ, 2 ≤ m →
      orderAtLeast F K P 1 ((functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K) →
      ¬ orderAtLeast F K P 1 (b.gen^(Fintype.card F ^ r) - b.gen) →
      let y := b.gen^(Fintype.card F ^ r)
      let v := ((residualFactor b).map τ).eval (C y)
      orderAtLeast F K P 0 y ∧ JetIntegral P v ∧
        orderAtLeast F K P m (jetValue ((functionFieldX F K)^(Fintype.card F ^ r) -
          functionFieldX F K) m v) := by
  filter_upwards [cofinite_fiber_root τ h0 hx hc b,
    cofinite_eval_integral τ h0 hx hc (residualFactor b),
    (linearTaylorPoles_projection F τ h0 hx hc b.gen).cofinite_integral,
    cofinite_integral F b.gen] with P hp hg ht ha
  intro r m hm hz hy
  have haQ := ha.pow_integral (Fintype.card F ^ r)
  have hv := hg _ haQ
  have hu : JetIntegral P (C (b.gen^(Fintype.card F ^ r)) - τ b.gen) := by
    intro n
    rw [map_sub]
    exact ((jetMatch_const haQ 0 (by decide : 0 < 1)).series n).sub (ht n)
  have h := hp r m hm hz
  rw [← fiber_factorization, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_comm] at h
  refine ⟨haQ, hv, jetValue_cancel_right hv hu hz (by omega : 0 < m) h ?_⟩
  rwa [map_sub, constantCoeff_C, h0]

omit h0 hx hc in
/-- 从剩余分支本身得到统一的好位置集合；不需要输入局部展开或同余证书。 -/
theorem cofinite_residual_graph_order (b : PowerBasis F⟮X⟯ K)
    (σ : K →+* PowerSeries (ResidualFiber b))
    (sv : constantCoeff (σ b.gen) = AdjoinRoot.root (residualFactor b))
    (sx : σ (algebraMap F⟮X⟯ K RatFunc.X) =
      C (algebraMap F⟮X⟯ (ResidualFiber b) RatFunc.X) + X)
    (sc : ∀ c : F, σ (algebraMap F⟮X⟯ K (RatFunc.C c)) =
      C (algebraMap F⟮X⟯ (ResidualFiber b) (RatFunc.C c))) :
    ∀ᶠ P : Place F K in cofinite, ∀ r m : ℕ, 2 ≤ m →
      orderAtLeast F K P 1 ((functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K) →
      ¬ orderAtLeast F K P 1 (b.gen^(Fintype.card F ^ r) - b.gen) →
      ∀ (N : ℕ) (A : Place F K →₀ ℤ) (a : Fin b.dim × Fin (N+1) → K),
      (∀ i, a i ∈ trueRiemannRochSpace F K A) →
      (∀ j < m, ∑ i, a i • coeff j (σ (projectionFamily F b N i)) = 0) →
      orderAtLeast F K P ((m : ℤ) - A P)
        (∑ i, a i * (projectionFamily F b N i)^(Fintype.card F ^ r)) := by
  obtain ⟨θ, ht, hX, hC, _⟩ := exists_projection_taylor_with_poles (F := F) b
  filter_upwards [cofinite_residual_root θ ht hX hC b,
    cofinite_integral F (functionFieldX F K)] with P hg hi
  intro r m hm hz hy N A a ha hv
  obtain ⟨hu, hv', he⟩ := hg r m hm hz hy
  obtain ⟨t, h⟩ := projectionRow_multiple b θ σ ht hX hC sv sx sc a hv
  exact residual_graph_order b θ a t hm h hi hu hz hv' he ha

end FormalDerivativeRiemann.GeneralFunctionField
