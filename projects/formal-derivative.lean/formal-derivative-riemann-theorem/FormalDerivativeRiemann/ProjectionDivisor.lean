import FormalDerivativeRiemann.EffectiveEuler
import FormalDerivativeRiemann.PlaceResiduePoints
import FormalDerivativeRiemann.CorrespondenceJet
import FormalDerivative.Algebra.FunctionFieldNorm
import FormalDerivative.Algebra.FunctionFieldInfinityDegree

/-!
# 投影到射影直线：拉回全部有理点并逐位置扣去一次固定点

有限纤维由 X^(q^r) - X 定义，无穷远纤维由 Y = 1/X 定义。
两者都取实际局部阶；剩余重数是逐位置相减，不是假设全局点数上界。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

def projectionPolynomial (F : Type*) [Field F] [Fintype F] (r : ℕ) : F[X] :=
  Polynomial.X ^ (Fintype.card F ^ r) - Polynomial.X

def projectionElement (r : ℕ) : ringOfIntegers F K :=
  algebraMap F[X] (ringOfIntegers F K) (projectionPolynomial F r)

theorem projectionElement_ne_zero {r : ℕ} (hr : 0 < r) :
    projectionElement F K r ≠ 0 := by
  apply (map_ne_zero_iff _ (ringOfIntegers.algebraMap_injective F K)).mpr
  exact Polynomial.X_pow_sub_X_ne_zero (one_lt_pow₀ Fintype.one_lt_card hr.ne')

/-- 对每个位于 r 次扩域内的有限闭点，投影多项式在该剩余域中为零。 -/
theorem projectionElement_mem {r : ℕ} (P : FinitePlace F K) (hd : placeDegree F K P ∣ r) :
    projectionElement F K r ∈ P.asIdeal := by
  have _ : P.asIdeal.IsMaximal := P.isMaximal
  let _ : Field (ringOfIntegers F K ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  have _ : Module.Finite F (ringOfIntegers F K ⧸ P.asIdeal) :=
    idealQuotient_finiteDimensional F K P.asIdeal P.ne_bot
  have _ := Module.finite_of_finite F (M := ringOfIntegers F K ⧸ P.asIdeal)
  let _ : Fintype (ringOfIntegers F K ⧸ P.asIdeal) := Fintype.ofFinite _
  obtain ⟨k, rfl⟩ := hd
  have hc : Fintype.card (ringOfIntegers F K ⧸ P.asIdeal) =
      Fintype.card F ^ placeDegree F K P := Module.card_eq_pow_finrank (K := F)
  rw [← Ideal.Quotient.eq_zero_iff_mem, projectionElement, projectionPolynomial,
    map_sub, map_pow, map_sub, map_pow, pow_mul, ← hc, FiniteField.pow_card_pow, sub_self]

def projectionPullback (r : ℕ) : Place F K →₀ ℤ :=
  (principalDivisorFinsupp F K (algebraMap (ringOfIntegers F K) K
    (projectionElement F K r))).embDomain Function.Embedding.inl +
  (infinityPartFinsupp F K (functionFieldXInv F K)).embDomain Function.Embedding.inr

theorem projectionPullback_inl {r : ℕ} (hr : 0 < r) (P : FinitePlace F K) :
    projectionPullback F K r (.inl P) =
      (multiplicity P.asIdeal (Ideal.span {projectionElement F K r}) : ℤ) := by
  rw [projectionPullback, Finsupp.add_apply, Finsupp.embDomain_of_notMem_range
    Function.Embedding.inr _ _ (by simp), add_zero]
  change Finsupp.embDomain Function.Embedding.inl _ (Function.Embedding.inl P) = _
  rw [Finsupp.embDomain_apply_self, principalDivisorFinsupp_apply,
    principalDivisor_algebraMap_eq_placeOrder F K P (projectionElement_ne_zero F K hr),
    placeOrder_algebraMap_eq_multiplicity F K P (projectionElement_ne_zero F K hr)]

theorem projectionPullback_inr (r : ℕ) (P : InfinityPlace F K) :
    projectionPullback F K r (.inr P) =
      if P.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
      then (P.asIdeal.ramificationIdx ↥(infinityPolynomials F K) : ℤ) else 0 := by
  rw [projectionPullback, Finsupp.add_apply, Finsupp.embDomain_of_notMem_range
    Function.Embedding.inl _ _ (by simp), zero_add]
  change Finsupp.embDomain Function.Embedding.inr _ (Function.Embedding.inr P) = _
  rw [Finsupp.embDomain_apply_self, infinityPartFinsupp_apply]
  split_ifs with h
  · rw [← infinityOrder_functionFieldXInv_eq_ramificationIdx F K P h,
      ← infinityCoord_eq, infinityPrincipalDivisor_infinityCoord_eq]
  · rfl

/-- 泛点上的范数计算给出整个拉回除子的次数，包括无穷远纤维。 -/
theorem trueDegree_projectionPullback {r : ℕ} (hr : 0 < r) :
    trueDegreeOf F K (projectionPullback F K r) =
      ((Module.finrank F⟮X⟯ K * (Fintype.card F ^ r + 1) : ℕ) : ℤ) := by
  have _ : Module.IsTorsionFree (Polynomial F) (ringOfIntegers F K) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (ringOfIntegers.algebraMap_injective F K)
  have _ : Module.IsTorsionFree (Polynomial F) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FunctionField.algebraMap_injective F K)
  have _ : Module.Finite (Polynomial F) (ringOfIntegers F K) :=
    IsIntegralClosure.finite (Polynomial F) F⟮X⟯ K (ringOfIntegers F K)
  have _ : Module.Free (Polynomial F) (ringOfIntegers F K) :=
    IsIntegralClosure.module_free (Polynomial F) F⟮X⟯ K (ringOfIntegers F K)
  rw [projectionPullback, trueDegreeOf_add, trueDegreeOf_embDomain_inl,
    trueDegreeOf_embDomain_inr F K _ (fun _ h => infinityPartFinsupp_mem_primesOver F K h)]
  change principalDivisorDegree F K (algebraMap (ringOfIntegers F K) K
    (projectionElement F K r)) + infinityPartDegree F K (functionFieldXInv F K) = _
  have hi := productFormula F K (inv_ne_zero (functionFieldX_ne_zero F K))
  rw [principalDivisorDegree_inv, principalDivisorDegree_functionFieldX] at hi
  rw [principalDivisorDegree_eq_natDegree_intNorm F K _ (projectionElement_ne_zero F K hr),
    Algebra.intNorm_eq_norm, projectionElement, Algebra.norm_algebraMap,
    Polynomial.natDegree_pow, IsIntegralClosure.rank (Polynomial F) F⟮X⟯ K (ringOfIntegers F K),
    projectionPolynomial, Polynomial.natDegree_X_pow_sub_X (one_lt_pow₀ Fintype.one_lt_card hr.ne')]
  unfold functionFieldXInv
  push_cast
  linarith

theorem projectionPullback_effective {r : ℕ} (hr : 0 < r) :
    IsTrueEffectiveDivisor F K (projectionPullback F K r) := by
  constructor
  · rintro (P | P)
    · rw [projectionPullback_inl F K hr]; positivity
    · rw [projectionPullback_inr]; split <;> simp
  · rintro (P | P) hp
    · rw [truePlaceDegree_inl] at hp
      have := placeDegree_pos F K P
      omega
    · rw [truePlaceDegree_inr] at hp
      rw [projectionPullback_inr]
      split_ifs at * with h
      · have := infinityDegree_pos_of_overZero F K P h
        omega
      · rfl

/-- 若 deg P 整除 r，则 P 在对应的拉回除子中至少出现一次。 -/
theorem projectionPullback_pos {r : ℕ} (hr : 0 < r)
    (P : AllowedPlace F K r) (hd : P.degree ∣ r) :
    1 ≤ projectionPullback F K r P.place := by
  rcases P with ⟨d, P | P⟩
  · change 1 ≤ projectionPullback F K r (.inl P.val)
    rw [projectionPullback_inl F K hr]
    have hdeg : placeDegree F K P.val = d.val := P.property
    have hmem := projectionElement_mem F K P.val (r := r) (by rw [hdeg]; exact hd)
    have hdiv : P.val.asIdeal ∣ Ideal.span {projectionElement F K r} :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
    have hfin := Ideal.finiteMultiplicity P.val.isMaximal.ne_top
      (show Ideal.span {projectionElement F K r} ≠ ⊥ by
        rw [Ne, Ideal.span_singleton_eq_bot]; exact projectionElement_ne_zero F K hr)
    have := multiplicity_pos_of_dvd hdiv hfin
    omega
  · change 1 ≤ projectionPullback F K r (.inr P.val)
    have hone : P.val.asIdeal ∈
        (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K) := P.property.1
    rw [projectionPullback_inr, ite_eq_left hone]
    have : P.val.asIdeal.IsPrime := P.val.isPrime
    have := Ideal.ramificationIdx_pos ↥(infinityPolynomials F K) P.val.asIdeal
    omega

/-- 固定点只扣一次；度数整除 r 是剩余域嵌入的充要条件。 -/
def fixedPlaceCode {r : ℕ} (hr : 0 < r) : BoundedEffectiveDivisor F K r :=
  fun P => if P.degree ∣ r then ⟨1, by omega⟩ else 0

def fixedPlaceDivisor {r : ℕ} (hr : 0 < r) : Place F K →₀ ℤ :=
  boundedDivisor F K (fixedPlaceCode F K hr)

theorem fixedPlaceDivisor_apply {r : ℕ} (hr : 0 < r) (P : AllowedPlace F K r) :
    fixedPlaceDivisor F K hr P.place = if P.degree ∣ r then 1 else 0 := by
  rw [fixedPlaceDivisor, boundedDivisor_apply_AllowedPlace_place, fixedPlaceCode]
  split <;> simp

theorem trueDegree_fixedPlaceDivisor {r : ℕ} (hr : 0 < r) :
    trueDegreeOf F K (fixedPlaceDivisor F K hr) =
      ((∑ d ∈ r.divisors, d * placeCount F K d : ℕ) : ℤ) := by
  rw [fixedPlaceDivisor, trueDegreeOf_boundedDivisor, boundedDivisorDegree,
    ← allowedPlace_sum_degree_dvd F K hr le_rfl]
  congr 1
  refine sum_congr rfl fun P _ => ?_
  rw [fixedPlaceCode]
  split <;> simp

def residualPlaceDivisor {r : ℕ} (hr : 0 < r) : Place F K →₀ ℤ :=
  projectionPullback F K r - fixedPlaceDivisor F K hr

theorem residualPlaceDivisor_effective {r : ℕ} (hr : 0 < r) :
    IsTrueEffectiveDivisor F K (residualPlaceDivisor F K hr) := by
  have ht := projectionPullback_effective F K hr
  constructor
  · intro P
    rw [residualPlaceDivisor, Finsupp.sub_apply, sub_nonneg]
    by_cases hp : P ∈ Set.range (AllowedPlace.place F K (n := r))
    · obtain ⟨A, rfl⟩ := hp
      rw [fixedPlaceDivisor_apply]
      split
      · exact projectionPullback_pos F K hr A ‹_›
      · exact ht.1 _
    · rw [fixedPlaceDivisor, boundedDivisor, Finsupp.mapDomain_of_notMem_range _ _ hp]
      exact ht.1 _
  · intro P hp
    rw [residualPlaceDivisor, Finsupp.sub_apply, ht.2 P hp, fixedPlaceDivisor,
      boundedDivisor_eq_zero_of_truePlaceDegree_eq_zero F K _ hp, sub_zero]

/-- 剩余计数取实际有效除子次数，非负性在每个位置上分别证明。 -/
def residualPlaceCount {r : ℕ} (hr : 0 < r) : ℕ :=
  (trueDegreeOf F K (residualPlaceDivisor F K hr)).toNat

theorem fixed_add_residual_degree {r : ℕ} (hr : 0 < r) :
    (∑ d ∈ r.divisors, d * placeCount F K d) + residualPlaceCount F K hr =
      Module.finrank F⟮X⟯ K * (Fintype.card F ^ r + 1) := by
  have hpos := trueDegreeOf_nonneg F K (residualPlaceDivisor_effective F K hr).1
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add, ← trueDegree_fixedPlaceDivisor F K hr, residualPlaceCount,
    Int.toNat_of_nonneg hpos, ← trueDegreeOf_add, residualPlaceDivisor, add_sub_cancel,
    trueDegree_projectionPullback F K hr]

theorem placeModelPointCount_add_residual (L : Type*) [Field L] [Fintype L] [Algebra F L]
    {r : ℕ} (hr : 0 < r) (hfin : Module.finrank F L = r) :
    placeModelPointCount F K L r + residualPlaceCount F K hr =
      Module.finrank F⟮X⟯ K * (Fintype.card F ^ r + 1) := by
  rw [placeModelPointCount_eq_sum_divisors F K L hfin]
  exact fixed_add_residual_degree F K hr

theorem derivative_projectionPolynomial {r : ℕ} (hr : 0 < r) :
    Polynomial.derivative (projectionPolynomial F r) = -1 := by
  rw [projectionPolynomial, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
    Nat.cast_pow, FiniteField.cast_card_eq_zero, zero_pow hr.ne', Polynomial.C_0,
    zero_mul, Polynomial.derivative_X, zero_sub]

/-- 底域因子只有一重；映上去后的全部重数来自投影本身的分歧。 -/
theorem projectionPullback_inl_ramification {r : ℕ} (hr : 0 < r)
    (P : FinitePlace F K) (hP : projectionElement F K r ∈ P.asIdeal) :
    projectionPullback F K r (.inl P) = (P.asIdeal.ramificationIdx F[X] : ℤ) := by
  let p := P.asIdeal.under F[X]
  let f := Submodule.IsPrincipal.generator p
  have hf : Ideal.span {f} = p := Submodule.IsPrincipal.span_singleton_generator p
  have hmem : projectionPolynomial F r ∈ p := hP
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (hf.symm ▸ hmem :
    projectionPolynomial F r ∈ Ideal.span {f})
  have hgout : g ∉ p := by
    intro hgin
    have hfin : f ∈ p := hf ▸ Ideal.subset_span (Set.mem_singleton f)
    have hder : Polynomial.derivative (projectionPolynomial F r) ∈ p := by
      rw [hg, Polynomial.derivative_mul]
      exact p.add_mem (p.mul_mem_left _ hgin) (p.mul_mem_right _ hfin)
    rw [derivative_projectionPolynomial F hr] at hder
    have hone : (1 : F[X]) ∈ p := by simpa using p.neg_mem hder
    have hx := (Ideal.mem_under F[X] P.asIdeal).mp hone
    rw [map_one] at hx
    exact P.isPrime.ne_top (eq_top_iff.mpr fun a _ => by
      simpa using P.asIdeal.mul_mem_left a hx)
  let ι := algebraMap F[X] (ringOfIntegers F K)
  have hfac : Ideal.span {projectionElement F K r} = p.map ι * Ideal.span {ι g} := by
    rw [← hf, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton,
      projectionElement, hg, map_mul]
  have hn : p.map ι * Ideal.span {ι g} ≠ ⊥ := by
    rw [← hfac, Ne, Ideal.span_singleton_eq_bot]
    exact projectionElement_ne_zero F K hr
  have hp : p.map ι ≠ ⊥ := by
    intro h
    exact hn (by rw [h, Ideal.bot_mul])
  have hnd : ¬ P.asIdeal ∣ Ideal.span {ι g} := by
    intro hd
    exact hgout ((Ideal.dvd_iff_le.mp hd) (Ideal.subset_span (Set.mem_singleton _)))
  rw [projectionPullback_inl F K hr, hfac,
    multiplicity_mul P.prime (Ideal.finiteMultiplicity P.isMaximal.ne_top hn),
    multiplicity_eq_zero_of_not_dvd hnd, add_zero,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p P.asIdeal hp]

/-- 在固定的有限位置，即使分歧，扣去简单的一重后仍留下 e(P)-1。 -/
theorem residualPlaceDivisor_inl_of_dvd {r : ℕ} (hr : 0 < r)
    (P : FinitePlace F K) (hd : placeDegree F K P ∣ r) :
    residualPlaceDivisor F K hr (.inl P) = (P.asIdeal.ramificationIdx F[X] : ℤ) - 1 := by
  let A : AllowedPlace F K r :=
    ⟨⟨placeDegree F K P, Nat.lt_succ_of_le (Nat.le_of_dvd hr hd)⟩, .inl ⟨P, rfl⟩⟩
  have hA : fixedPlaceDivisor F K hr (.inl P) = 1 := by
    change fixedPlaceDivisor F K hr A.place = 1
    rw [fixedPlaceDivisor_apply, ite_eq_left (show A.degree ∣ r from hd)]
  rw [residualPlaceDivisor, Finsupp.sub_apply, hA,
    projectionPullback_inl_ramification F K hr P (projectionElement_mem F K P hd)]

/-- 无穷远纤维也按分歧重数扣去简单的一重。 -/
theorem residualPlaceDivisor_inr_of_dvd {r : ℕ} (hr : 0 < r)
    (P : InfinityPlace F K) (hp : infinityOverZero F K P) (hd : infinityDegree F K P ∣ r) :
    residualPlaceDivisor F K hr (.inr P) =
      (P.asIdeal.ramificationIdx ↥(infinityPolynomials F K) : ℤ) - 1 := by
  let A : AllowedPlace F K r :=
    ⟨⟨infinityDegree F K P, Nat.lt_succ_of_le (Nat.le_of_dvd hr hd)⟩, .inr ⟨P, hp, rfl⟩⟩
  have hA : fixedPlaceDivisor F K hr (.inr P) = 1 := by
    change fixedPlaceDivisor F K hr A.place = 1
    rw [fixedPlaceDivisor_apply, ite_eq_left (show A.degree ∣ r from hd)]
  have hm : P.asIdeal ∈
      (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K) := hp
  rw [residualPlaceDivisor, Finsupp.sub_apply, hA, projectionPullback_inr, ite_eq_left hm]

theorem eulerB_add_residual {r : ℕ} (hr : 0 < r) :
    eulerB F K r + residualPlaceCount F K hr =
      (Module.finrank F⟮X⟯ K : ℂ) * ((Fintype.card F : ℂ) ^ r + 1) := by
  have h := congrArg (Nat.cast : ℕ → ℂ) (fixed_add_residual_degree F K hr)
  push_cast at h
  exact h

/-- 非零函数满足指定的局部消失阶时，总次数受极点预算约束。
这里的重数比较直接发生在真实位置上。 -/
theorem degree_bound_of_place_orders {m t a : ℕ} {T B : Place F K →₀ ℤ}
    (ht : trueDegreeOf F K T = t) (hb : trueDegreeOf F K B ≤ a)
    {f : K} (hf : f ≠ 0)
    (hord : ∀ P, (m : ℤ) * T P ≤ B P + trueDivisorFinsupp F K f P) :
    m * t ≤ a := by
  have hm : trueDegreeOf F K (m • T) = (m : ℤ) * (t : ℤ) := by
    clear hord
    induction m with
    | zero => simp [trueDegreeOf_zero]
    | succ m ih =>
      rw [succ_nsmul, trueDegreeOf_add, ih, ht, Nat.cast_succ, add_mul, one_mul]
  let D := B + trueDivisorFinsupp F K f - m • T
  have hpos : 0 ≤ trueDegreeOf F K D := by
    apply trueDegreeOf_nonneg
    intro P
    unfold D
    rw [Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.smul_apply, nsmul_eq_mul]
    exact sub_nonneg.mpr (hord P)
  have he := trueDegreeOf_add F K D (m • T)
  rw [show D + m • T = B + trueDivisorFinsupp F K f by exact sub_add_cancel _ _,
    trueDegreeOf_add, trueDegreeOf_trueDivisorFinsupp F K hf, hm] at he
  have : (m : ℤ) * (t : ℤ) ≤ (a : ℤ) := by omega
  exact_mod_cast this

/-- 在固定点和剩余两条线上分别提供函数，直接从局部消失阶得到双侧误差。
不假设两个计数各自的上界。 -/
theorem projection_error_of_place_orders {r m b g : ℕ} (hr : 0 < r)
    (hm : 0 < m) (hq : Fintype.card F ^ r = m^2)
    {B₁ B₂ : Place F K →₀ ℤ} {f₁ f₂ : K} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hb₁ : trueDegreeOf F K B₁ ≤ ((m^2 - 1 + m^2 * (m*1 + b + g) : ℕ) : ℤ))
    (hb₂ : trueDegreeOf F K B₂ ≤
      ((m^2 - 1 + m^2 * (m*(Module.finrank F⟮X⟯ K - 1) + b + g) : ℕ) : ℤ))
    (h₁ : ∀ P, (m : ℤ) * fixedPlaceDivisor F K hr P ≤ B₁ P + trueDivisorFinsupp F K f₁ P)
    (h₂ : ∀ P, (m : ℤ) * residualPlaceDivisor F K hr P ≤ B₂ P + trueDivisorFinsupp F K f₂ P) :
    |((∑ d ∈ r.divisors, d * placeCount F K d : ℕ) : ℝ) - ((m : ℝ)^2 + 1)| ≤
      ((b + g + 1 : ℕ) : ℝ) * m := by
  have htotal := fixed_add_residual_degree F K hr
  rw [hq] at htotal
  have he := Nat.sub_add_cancel (show 1 ≤ Module.finrank F⟮X⟯ K from Module.finrank_pos)
  have ht : trueDegreeOf F K (residualPlaceDivisor F K hr) = (residualPlaceCount F K hr : ℤ) :=
    (Int.toNat_of_nonneg (trueDegreeOf_nonneg F K (residualPlaceDivisor_effective F K hr).1)).symm
  apply point_error_of_residual_intersection (R := residualPlaceCount F K hr)
    (e := Module.finrank F⟮X⟯ K - 1)
  · rwa [he]
  · have h := degree_bound_of_place_orders F K (trueDegree_fixedPlaceDivisor F K hr) hb₁ hf₁ h₁
    simpa only [one_mul] using graph_intersection_le_of_multiplicity (e := 1) (b := b) (g := g) hm h
  · exact graph_intersection_le_of_multiplicity (b := b) (g := g) hm
      (degree_bound_of_place_orders F K ht hb₂ hf₂ h₂)

end

end FormalDerivativeRiemann.GeneralFunctionField
