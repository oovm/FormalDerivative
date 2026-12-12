import FormalDerivativeRiemann.ResidualLocalOrder

/-!
# 两坐标固定时的二阶刚性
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

variable (b : PowerBasis F⟮X⟯ K)

/-- 对每个固定函数，在同一个有限例外集外，X 的一阶或二阶位移
同时控制该函数的位移；原始元只需先固定到一阶。 -/
theorem cofinite_coordinate_motion (a : K) :
    ∀ᶠ P : Place F K in cofinite, ∀ r : ℕ, ∀ n : ℕ, 1 ≤ n → n ≤ 2 →
      orderAtLeast F K P n ((functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K) →
      orderAtLeast F K P 1 (b.gen^(Fintype.card F ^ r) - b.gen) →
      orderAtLeast F K P n (a^(Fintype.card F ^ r) - a) := by
  obtain ⟨τ, h0, hx, hc, _⟩ := exists_projection_taylor_with_poles (F := F) b
  obtain ⟨f, _, rfl⟩ := b.exists_eq_aeval a
  let j := algebraMap F⟮X⟯ K
  have hi : ∀ᶠ P : Place F K in cofinite, ∀ i ∈ range (f.natDegree+1), ∀ r m : ℕ, 2 ≤ m →
      orderAtLeast F K P 1 ((functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K) →
      JetMatch P ((functionFieldX F K)^(Fintype.card F ^ r) - functionFieldX F K) m
        (τ (j (f.coeff i))) ((j (f.coeff i))^(Fintype.card F ^ r)) :=
    (eventually_all_finset _).mpr fun i _ => cofinite_jetMatch_ratFunc τ h0 hx hc (f.coeff i)
  filter_upwards [hi, cofinite_generator_match τ h0 hx hc b] with P ht hg
  intro r n hn hn' hz hy
  let φ := (FiniteField.frobeniusAlgHom F K ^ r).toRingHom
  have hφ (a : K) : φ a = a^(Fintype.card F ^ r) := iterate_finiteFrobenius_apply F K r a
  have hz1 := hz.weaken (b := 1) (by omega)
  have h := jetMatch_eval_map f (τ.comp j) (φ.comp j) (by decide : 0 < 2) hz1
    (fun i h => by rw [RingHom.comp_apply, RingHom.comp_apply, hφ]; exact ht i h r 2 le_rfl hz1)
    (show JetMatch P _ 2 (τ b.gen) (φ b.gen) from by rw [hφ]; exact hg r 2 le_rfl hz1 hy)
  rw [← Polynomial.map_map, ← Polynomial.map_map, Polynomial.eval_map_apply,
    Polynomial.eval_map_apply, Polynomial.eval_map_algebraMap, hφ] at h
  have hm := (h.series 1).mul hz
  rw [zero_add] at hm
  have he := (h.error.weaken (b := (n : ℤ)) (by omega)).add hm
  simpa [jetValue, sum_range_succ, coeff_zero_eq_constantCoeff, h0, sub_add_eq_sub_sub] using he

theorem integral_order_iff_mem_pow (p : FinitePlace F K) (a : ringOfIntegers F K) (n : ℕ) :
    orderAtLeast F K (.inl p) n (algebraMap (ringOfIntegers F K) K a) ↔
      a ∈ p.asIdeal ^ n := by
  by_cases ha : a = 0
  · simp [ha, orderAtLeast]
  have hin : Function.Injective (algebraMap (ringOfIntegers F K) K) :=
    IsFractionRing.injective _ _
  have hne := (map_ne_zero_iff _ hin).mpr ha
  rw [orderAtLeast, or_iff_right hne, trueDivisorFinsupp_inl,
    principalDivisor_algebraMap_eq_placeOrder F K p ha,
    placeOrder_algebraMap_eq_multiplicity F K p ha, Nat.cast_le,
    ← (Ideal.finiteMultiplicity p.isMaximal.ne_top (show Ideal.span {a} ≠ ⊥ by
      rwa [Ne, Ideal.span_singleton_eq_bot])).pow_dvd_iff_le_multiplicity,
    Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]

end FormalDerivativeRiemann.GeneralFunctionField
