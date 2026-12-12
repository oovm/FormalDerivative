import FormalDerivativeRiemann.DiagonalGeneratorMatch

/-!
# 一般可分投影的单侧平方根点数界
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

variable (F K)

/-- 一个固定有效除子覆盖所有坏位置及所有真实无穷远点。 -/
theorem fixed_exception_budget {good : Place F K → Prop} (hg : ∀ᶠ P in cofinite, good P) :
    ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧
      ∀ r (hr : 0 < r) (P : Place F K), fixedPlaceDivisor F K hr P ≤ D P ∨
        (fixedPlaceDivisor F K hr P = 1 ∧ good P ∧
          ∃ p : FinitePlace F K, P = .inl p ∧ placeDegree F K p ∣ r) := by
  let S := (eventually_cofinite.mp hg).toFinset
  let E : Place F K →₀ ℤ := ∑ p ∈ S, Finsupp.single p (1 : ℤ)
  have he (P : Place F K) : E P = if P ∈ S then 1 else 0 := by
    simp [E, Finsupp.single_apply]
  have he0 (P : Place F K) : 0 ≤ E P := by rw [he]; split <;> simp
  let D := E + projectionPullback F K 1
  have hi := (projectionPullback_effective F K (by decide : 0 < 1)).1
  have hd : 0 ≤ D := add_nonneg (show 0 ≤ E from he0) hi
  refine ⟨D, hd, ?_⟩
  intro r hr P
  by_cases hp : P ∈ Set.range (AllowedPlace.place F K (n := r))
  · obtain ⟨A, rfl⟩ := hp
    rw [fixedPlaceDivisor_apply]
    by_cases h : A.degree ∣ r
    · rw [ite_eq_left h]
      by_cases hgood : good A.place
      · rcases A with ⟨d, p | p⟩
        · right
          refine ⟨rfl, hgood, p.val, rfl, ?_⟩
          rw [show placeDegree F K p.val = d.val from p.property]
          exact h
        · left
          have hpos := projectionPullback_pos F K hr (⟨d, .inr p⟩ : AllowedPlace F K r) h
          change 1 ≤ projectionPullback F K r (.inr p.val) at hpos
          change 1 ≤ E (.inr p.val) + projectionPullback F K 1 (.inr p.val)
          rw [projectionPullback_inr] at hpos ⊢
          exact hpos.trans (le_add_of_nonneg_left (he0 _))
      · left
        have hmem : A.place ∈ S := (Set.Finite.mem_toFinset _).mpr hgood
        change 1 ≤ E A.place + projectionPullback F K 1 A.place
        rw [he, ite_eq_left hmem]
        exact le_add_of_nonneg_right (hi _)
    · rw [ite_eq_right h]
      exact Or.inl (hd _)
  · rw [fixedPlaceDivisor, boundedDivisor, Finsupp.mapDomain_of_notMem_range _ _ hp]
    exact Or.inl (hd _)

/-- 局部重数为 m；固定坏点的预算仅增加 m deg D。 -/
theorem count_le_of_exceptional_orders {T : Place F K →₀ ℤ} {t e m c : ℕ}
    (ht : trueDegreeOf F K T = (t : ℤ)) (hm : 0 < m)
    {A B D : Place F K →₀ ℤ} {f : K} (hf : f ≠ 0)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hfmem : f ∈ trueRiemannRochSpace F K (A + m^2 • B))
    (hdeg : trueDegreeOf F K (A + m^2 • B) ≤ ((m^2 - 1 + m^2 * (m*e+c) : ℕ) : ℤ))
    (ho : ∀ P, T P ≤ D P ∨
      (T P = 1 ∧ orderAtLeast F K P ((m : ℤ) - A P) f)) :
    t ≤ e * m^2 + (c + (trueDegreeOf F K D).toNat + 1) * m := by
  let g := (trueDegreeOf F K D).toNat
  have hd : trueDegreeOf F K (A + m^2 • B + m • D) ≤
      ((m^2 - 1 + m^2 * (m*e+c+g) : ℕ) : ℤ) := by
    rw [trueDegreeOf_add, trueDegreeOf_nsmul_graph, Nat.mul_add (m^2) (m*e+c) g,
      ← Nat.add_assoc, Nat.cast_add]
    apply add_le_add hdeg
    rw [Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) m)
      (show trueDegreeOf F K D ≤ (g : ℤ) by unfold g; omega) (trueDegreeOf_nonneg F K hD) (by positivity)
  have h := degree_bound_of_place_orders F K (m := m) ht hd hf
  apply graph_intersection_le_of_multiplicity hm
  apply h
  intro P
  have hbase := (mem_trueRiemannRochSpace_iff F K hf).mp hfmem P
  rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  rcases ho P with h | ⟨ht, hv⟩
  · have hh := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg m)
    linarith
  · rw [ht, mul_one, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    have hb := mul_nonneg (Int.natCast_nonneg (m^2)) (show 0 ≤ B P from hB P)
    have hd' := mul_nonneg (Int.natCast_nonneg m) (show 0 ≤ D P from hD P)
    have hh := hv.resolve_left hf
    linarith

/-- 局部重数为 m；固定坏点的预算仅增加 m deg D。 -/
theorem fixed_count_le_of_orders {r m c : ℕ} (hr : 0 < r) (hm : 0 < m)
    {A B D : Place F K →₀ ℤ} {f : K} (hf : f ≠ 0)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hfmem : f ∈ trueRiemannRochSpace F K (A + m^2 • B))
    (hdeg : trueDegreeOf F K (A + m^2 • B) ≤ ((m^2 - 1 + m^2 * (m*1+c) : ℕ) : ℤ))
    (ho : ∀ P, fixedPlaceDivisor F K hr P ≤ D P ∨
      (fixedPlaceDivisor F K hr P = 1 ∧ orderAtLeast F K P ((m : ℤ) - A P) f)) :
    (∑ d ∈ r.divisors, d * placeCount F K d) ≤
      m^2 + (c + (trueDegreeOf F K D).toNat + 1) * m := by
  simpa only [one_mul] using count_le_of_exceptional_orders F K (e := 1)
    (trueDegree_fixedPlaceDivisor F K hr) hm hf hB hD hfmem hdeg ho

variable {K}

/-- 完整常数域上，所有充分大的平方层都有统一的单侧平方根界。 -/
theorem exists_fixed_count_upper (hfull : FullConstantField F K) :
    ∃ C M : ℕ, ∀ m r : ℕ, 0 < r → M ≤ m → Fintype.card F ^ r = m^2 →
      (∑ d ∈ r.divisors, d * placeCount F K d) ≤ m^2 + C*m := by
  let b := Field.powerBasisOfFiniteOfSeparable F⟮X⟯ K
  obtain ⟨τ, h0, hx, hc, c, M, h⟩ := exists_diagonal_projection_witness F hfull b
  obtain ⟨D, hD, hgood⟩ := fixed_exception_budget F K
    ((cofinite_generator_match τ h0 hx hc b).and (cofinite_integral F b.gen))
  refine ⟨c + (trueDegreeOf F K D).toNat + 1, max 2 M, ?_⟩
  intro m r hr hm hq
  obtain ⟨N, A, B, a, _, hB, _, _, ha, _, hv, hf, hmem, hdeg⟩ := h m r (by omega) hq
  apply fixed_count_le_of_orders F K hr (by omega : 0 < m) hf hB hD hmem hdeg
  intro P
  rcases hgood r hr P with hd | ⟨ht, ⟨hg, hi⟩, p, rfl, hp⟩
  · exact Or.inl hd
  refine Or.inr ⟨ht, ?_⟩
  have hX : orderAtLeast F K (.inl p) 0 (functionFieldX F K) := by
    rw [functionFieldX_eq_algebraMap_X]
    exact finite_integral_order p _
  have hgen := hg r m (by omega) (finite_frobenius_error p _ hX hp)
    (finite_frobenius_error p _ hi hp)
  have hlocal := diagonal_order_of_generator_match b τ hx p hp (by omega : 2 ≤ m) hgen a ha hv
  rwa [hq] at hlocal

end FormalDerivativeRiemann.GeneralFunctionField
