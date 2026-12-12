import FormalDerivativeRiemann.JetProductOrder

/-!
# 从原始元的单个同余到整个对角线辅助函数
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

/-- 有限位置上的整函数。 -/
theorem finite_integral_order (P : FinitePlace F K) (a : ringOfIntegers F K) :
    orderAtLeast F K (.inl P) 0 (algebraMap (ringOfIntegers F K) K a) := by
  by_cases ha : a = 0
  · exact Or.inl (by rw [ha, map_zero])
  right
  rw [trueDivisorFinsupp_inl, principalDivisor_algebraMap_eq_placeOrder F K P ha,
    placeOrder_algebraMap_eq_multiplicity F K P ha]
  exact Int.natCast_nonneg _

private theorem residue_fixed {S T : Type*} [CommRing S] [Field T] [Fintype T]
    (ρ : S →+* T) (a : S) (k : ℕ) : ρ (a ^ (Fintype.card T ^ k) - a) = 0 := by
  rw [map_sub, map_pow, FiniteField.pow_card_pow, sub_self]

/-- 闭点次数整除 r 时，任意局部整元模该点由 Q 次幂固定。 -/
theorem finite_frobenius_error (P : FinitePlace F K) (a : K)
    (ha : orderAtLeast F K (.inl P) 0 a) {r : ℕ} (hr : placeDegree F K P ∣ r) :
    orderAtLeast F K (.inl P) 1 (a^(Fintype.card F ^ r) - a) := by
  have hFBK : IsScalarTower F (ringOfIntegers F K) K := twoChart_f_b0_k_tower F K
  have hmem : a ∈ codimLocalSub (K := K) P := by
    apply mem_codimLocalSub_of_valuation_le_one
    by_cases ha0 : a = 0
    · rw [ha0, map_zero]; exact zero_le_one
    have h := ha.resolve_left ha0
    rw [trueDivisorFinsupp_inl, principalDivisor_eq_placeOrder F K P ha0] at h
    exact (codimOrder_nonneg_iff_valuation_le_one F K (P := P) (p := .inl P)
      (fun z => by rw [placeOrderFull_inl, placeOrder]) ha0).mp h
  let u : codimLocalSub (K := K) P := ⟨a, hmem⟩
  have _ : P.asIdeal.IsMaximal := P.isMaximal
  let _ : Field (ringOfIntegers F K ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  have _ : Module.Finite F (ringOfIntegers F K ⧸ P.asIdeal) :=
    idealQuotient_finiteDimensional F K P.asIdeal P.ne_bot
  have _ := Module.finite_of_finite F (M := ringOfIntegers F K ⧸ P.asIdeal)
  let _ : Fintype (ringOfIntegers F K ⧸ P.asIdeal) := Fintype.ofFinite _
  have hc : Fintype.card (ringOfIntegers F K ⧸ P.asIdeal) =
      Fintype.card F ^ placeDegree F K P := Module.card_eq_pow_finrank (K := F)
  have hz : codimResMap (K := K) P (u ^ (Fintype.card F ^ r) - u) = 0 := by
    obtain ⟨k, rfl⟩ := hr
    rw [pow_mul, ← hc]
    exact residue_fixed (codimResMap (K := K) P) u k
  simpa only [Subalgebra.coe_sub, Subalgebra.coe_pow] using
    orderAtLeast_of_residue_zero F K P _ hz

/-- 仅需验证原始元，第二因子族中的两个指数没有上界要求。 -/
theorem projectionFamily_jetMatch (b : PowerBasis F⟮X⟯ K) (τ : K →+* PowerSeries K)
    (hτ : τ (functionFieldX F K) = C (functionFieldX F K) + X)
    {Q : ℕ} (hm : 2 ≤ m) (hx : orderAtLeast F K P 0 (functionFieldX F K))
    (hz : orderAtLeast F K P 1 ((functionFieldX F K)^Q - functionFieldX F K))
    (hgen : JetMatch P ((functionFieldX F K)^Q - functionFieldX F K) m
      (τ b.gen) (b.gen ^ Q)) (N : ℕ) (i : Fin b.dim × Fin (N+1)) :
    JetMatch P ((functionFieldX F K)^Q - functionFieldX F K) m
      (τ (projectionFamily F b N i)) ((projectionFamily F b N i)^Q) := by
  have hbase := jetMatch_shift hx hz hm
  rw [add_sub_cancel, ← hτ] at hbase
  have hpow := (hbase.pow hz (by omega) i.2.val).mul (hgen.pow hz (by omega) i.1.val) hz
  unfold projectionFamily
  rw [PowerBasis.coe_basis]
  change JetMatch _ _ _ (τ ((functionFieldX F K)^i.2.val * b.gen^i.1.val))
    (((functionFieldX F K)^i.2.val * b.gen^i.1.val)^Q)
  rw [map_mul, map_pow, map_pow, mul_pow, pow_right_comm (functionFieldX F K),
    pow_right_comm b.gen]
  exact hpow

/-- 对角线图限制的真实位置重数。只留下原始元高阶同余。 -/
theorem diagonal_order_of_generator_match (b : PowerBasis F⟮X⟯ K)
    (τ : K →+* PowerSeries K) (hτ : τ (functionFieldX F K) = C (functionFieldX F K) + X)
    (p : FinitePlace F K) {r : ℕ} (hr : placeDegree F K p ∣ r)
    (hm : 2 ≤ m) (hgen : JetMatch (.inl p : Place F K)
      ((functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K) m
      (τ b.gen) (b.gen ^ (Fintype.card F ^ r))) {N : ℕ}
    (a : Fin b.dim × Fin (N+1) → K) {A : Place F K →₀ ℤ}
    (ha : ∀ i, a i ∈ trueRiemannRochSpace F K A)
    (hv : ∀ j < m, ∑ i, a i • coeff j (τ (projectionFamily F b N i)) = 0) :
    orderAtLeast F K (.inl p) ((m : ℤ) - A (.inl p))
      (∑ i, a i * (projectionFamily F b N i)^(Fintype.card F ^ r)) := by
  have hx : orderAtLeast F K (.inl p) 0 (functionFieldX F K) := by
    rw [functionFieldX_eq_algebraMap_X]
    exact finite_integral_order p _
  have hz := finite_frobenius_error p _ hx hr
  exact diagonal_graph_order_of_jet_approx a (fun i => τ (projectionFamily F b N i))
    (fun i => (projectionFamily F b N i)^(Fintype.card F ^ r)) _ ha hv
    (fun i => (projectionFamily_jetMatch b τ hτ hm hx hz hgen N i).error)

end FormalDerivativeRiemann.GeneralFunctionField
