import FormalDerivativeRiemann.FunctionFieldPlaceFiniteness
import FormalDerivative.Algebra.FunctionFieldInfinityRelNormFactorization

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 无穷远图素位的有限纤维

倒数图 `F[X⁻¹]` 与 `F[X]` 同构，故非零底素理想同样有唯一的首一规范化
生成元（以 `degY` 计次数），其上方的无穷远位置类型有限，并且

`infinityDegree Q = basePrimeDegreeY p · inertiaDeg Q p`。

这是把有限位置的按次数 Euler 乘积扩展到包含无穷远位置所需的局部有限性。
-/

namespace FormalDerivativeRiemann
namespace GeneralFunctionField

open Polynomial IsDedekindDomain FormalDerivative Submodule.IsPrincipal
open scoped BigOperators Polynomial RatFunc nonZeroDivisors

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 无穷远下方基曲线素理想非零。 -/
theorem underInfinityPolynomial_ne_bot (Q : InfinityPlace F K) :
    Q.asIdeal.under ↥(infinityPolynomials F K) ≠ ⊥ :=
  Ideal.under_ne_bot (A := ↥(infinityPolynomials F K)) Q.ne_bot

/-- 无穷远下方基曲线素理想极大。 -/
theorem underInfinityPolynomial_isMaximal (Q : InfinityPlace F K) :
    (Q.asIdeal.under ↥(infinityPolynomials F K)).IsMaximal :=
  Ideal.IsMaximal.of_isMaximal_liesOver
    (p := Q.asIdeal.under ↥(infinityPolynomials F K)) (P := Q.asIdeal)

/-- 无穷远位置到下方素理想的 `primesOver` 元素。 -/
noncomputable def infinityPlaceFiberToPrimesOver
    (p : Ideal ↥(infinityPolynomials F K))
    {Q : InfinityPlace F K} (hQ : Q.asIdeal.under ↥(infinityPolynomials F K) = p) :
    p.primesOver (InfinityIntegers F K) :=
  ⟨Q.asIdeal, Q.isPrime, by rw [← hQ]; infer_instance⟩

/-- 每个下方无穷远素理想上的位置纤维是有限类型。 -/
noncomputable instance fintypeInfinityFiberUnder
    (p : Ideal ↥(infinityPolynomials F K)) [p.IsMaximal] :
    Fintype {Q : InfinityPlace F K // Q.asIdeal.under ↥(infinityPolynomials F K) = p} := by
  classical
  let f : {Q : InfinityPlace F K // Q.asIdeal.under ↥(infinityPolynomials F K) = p}
      → p.primesOver (InfinityIntegers F K) :=
    fun Q => infinityPlaceFiberToPrimesOver F K p Q.2
  apply Fintype.ofInjective f
  intro Q R h
  apply Subtype.ext
  apply HeightOneSpectrum.ext
  exact congrArg Subtype.val h

/-- 无穷远位置次数是底素理想次数的倍数。 -/
theorem basePrimeDegreeY_dvd_infinityDegree (Q : InfinityPlace F K) :
    basePrimeDegreeY F K (Q.asIdeal.under ↥(infinityPolynomials F K)) ∣
      infinityDegree F K Q := by
  rw [infinityDegree_eq_basePrimeDegreeY_mul_inertiaDeg F K Q]
  exact ⟨Q.asIdeal.inertiaDeg ↥(infinityPolynomials F K), rfl⟩

/-- 真正位于无穷远点 `Y = X⁻¹ = 0` 上方的位置有限类型。 -/
noncomputable instance fintypeInfinityOverZero :
    Fintype {Q : InfinityPlace F K // infinityOverZero F K Q} :=
  Fintype.ofEquiv _ (infinityPrimesOverChartXEquivHeightOne F K)

/-- 无穷远位置的次数为正。 -/
theorem infinityDegree_pos_of_overZero (Q : InfinityPlace F K)
    (hQ : infinityOverZero F K Q) : 0 < infinityDegree F K Q := by
  rw [infinityDegree_eq_inertiaDeg F K Q hQ]
  exact Ideal.inertiaDeg_pos (R := ↥(infinityPolynomials F K)) (q := Q.asIdeal)

/-- 无穷远位置集合有限。 -/
theorem finite_setOf_infinityOverZero :
    {Q : InfinityPlace F K | infinityOverZero F K Q}.Finite := by
  classical
  have hset : {Q : InfinityPlace F K | infinityOverZero F K Q}
      = Set.range (fun Q : {Q : InfinityPlace F K // infinityOverZero F K Q} => Q.1) := by
    ext Q
    constructor
    · intro hQ
      exact ⟨⟨Q, hQ⟩, rfl⟩
    · rintro ⟨Q, rfl⟩
      exact Q.2
  rw [hset]
  exact Set.finite_range _

/-- 底理想经倒数图等价映回 `F[X]`。 -/
noncomputable def infinityBaseMap (p : Ideal ↥(infinityPolynomials F K)) :
    Ideal (Polynomial F) :=
  p.map (infinityPolynomialsAlgEquiv F K).symm.toRingHom

/-- `infinityBaseMap` 再映回原图表得到原理想。 -/
theorem infinityBaseMap_map (p : Ideal ↥(infinityPolynomials F K)) :
    (infinityBaseMap F K p).map (infinityPolynomialsAlgEquiv F K).toRingHom = p := by
  unfold infinityBaseMap
  rw [Ideal.map_map]
  have hcomp : (infinityPolynomialsAlgEquiv F K).toRingHom.comp
      (infinityPolynomialsAlgEquiv F K).symm.toRingHom =
      RingHom.id ↥(infinityPolynomials F K) := by
    ext x
    exact congrArg Subtype.val ((infinityPolynomialsAlgEquiv F K).apply_symm_apply x)
  rw [hcomp, Ideal.map_id]

/-- 由 `F[X]` 的首一多项式在倒数图中生成底理想。 -/
noncomputable def infinityBaseIdeal (g : Polynomial F) :
    Ideal ↥(infinityPolynomials F K) :=
  (Ideal.span {g}).map (infinityPolynomialsAlgEquiv F K).toRingHom

/-- 倒数图底素理想次数等于映回 `F[X]` 后的次数。 -/
theorem basePrimeDegreeY_eq_basePrimeDegree_infinityBaseMap
    (p : Ideal ↥(infinityPolynomials F K)) :
    basePrimeDegreeY F K p = basePrimeDegree (F := F) (infinityBaseMap F K p) := by
  have hp'span : infinityBaseMap F K p =
      Ideal.span {(infinityPolynomialsAlgEquiv F K).symm (generator p)} := by
    unfold infinityBaseMap
    conv_lhs => rw [← Ideal.span_singleton_generator p]
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hgen : Associated (generator (infinityBaseMap F K p))
      ((infinityPolynomialsAlgEquiv F K).symm (generator p)) := by
    rw [← Ideal.span_singleton_eq_span_singleton, Ideal.span_singleton_generator, hp'span]
  rw [basePrimeDegree, basePrimeDegreeY, degY]
  exact Polynomial.natDegree_eq_of_degree_eq
    (Polynomial.degree_eq_degree_of_associated hgen.symm)

/-- **固定无穷远次数的位置只有有限多个**（集合有限性）。 -/
theorem finite_setOf_infinityDegree_eq (n : ℕ) :
    {Q : InfinityPlace F K | infinityDegree F K Q = n}.Finite := by
  classical
  let e := infinityPolynomialsAlgEquiv F K
  let S : Finset (Polynomial F) := monicPolysOfDegreeDvd F n
  let U : Set (InfinityPlace F K) := ⋃ g ∈ (S : Set (Polynomial F)),
    {Q | Q.asIdeal.under ↥(infinityPolynomials F K) = infinityBaseIdeal F K g}
  have hUfin : U.Finite := by
    apply Set.Finite.biUnion S.finite_toSet
    intro g hg
    by_cases hex : ∃ Q : InfinityPlace F K,
        Q.asIdeal.under ↥(infinityPolynomials F K) = infinityBaseIdeal F K g
    · obtain ⟨Q0, hQ0⟩ := hex
      haveI hpmax : (infinityBaseIdeal F K g).IsMaximal := by
        rw [← hQ0]
        exact underInfinityPolynomial_isMaximal F K Q0
      exact Set.Finite.ofFinset (Finset.univ.image fun Q :
        {Q : InfinityPlace F K //
          Q.asIdeal.under ↥(infinityPolynomials F K) = infinityBaseIdeal F K g} => Q.1) (by
          intro Q
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨Q', rfl⟩; exact Q'.2
          · intro hQ; exact ⟨⟨Q, hQ⟩, rfl⟩)
    · have h_empty : {Q : InfinityPlace F K |
          Q.asIdeal.under ↥(infinityPolynomials F K) = infinityBaseIdeal F K g} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun Q hQ => hex ⟨Q, hQ⟩
      rw [h_empty]
      exact Set.finite_empty
  refine Set.Finite.subset hUfin ?_
  intro Q hQ
  have hQn : infinityDegree F K Q = n := hQ
  let p := Q.asIdeal.under ↥(infinityPolynomials F K)
  have hp0 : p ≠ ⊥ := underInfinityPolynomial_ne_bot F K Q
  let p' := infinityBaseMap F K p
  have hp'0 : p' ≠ ⊥ := by
    intro hbot
    have hmap := infinityBaseMap_map F K p
    change p'.map e.toRingHom = p at hmap
    rw [hbot, Ideal.map_bot] at hmap
    exact hp0 hmap.symm
  let g := basePrimeMonicGenerator F p' hp'0
  have hgmonic : g.Monic := basePrimeMonicGenerator_monic F p' hp'0
  have hdegY : basePrimeDegreeY F K p = g.natDegree := by
    rw [basePrimeMonicGenerator_natDegree]
    exact basePrimeDegreeY_eq_basePrimeDegree_infinityBaseMap F K p
  have hgdeg : g.natDegree ∣ n := by
    have hdvd := basePrimeDegreeY_dvd_infinityDegree F K Q
    rw [hQn] at hdvd
    rwa [hdegY] at hdvd
  have hgpos : 0 < g.natDegree := by
    by_contra hdeg
    have hdeg0 : g.natDegree = 0 := Nat.eq_zero_of_not_pos hdeg
    have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hgmonic hdeg0
    have hp'top : p' = ⊤ := by
      rw [span_basePrimeMonicGenerator F p' hp'0]
      change Ideal.span {g} = ⊤
      rw [hg1]
      simp
    have hptop : p = ⊤ := by
      have hmap := infinityBaseMap_map F K p
      change p'.map e.toRingHom = p at hmap
      rw [hp'top, Ideal.map_top] at hmap
      exact hmap.symm
    exact Ideal.IsMaximal.ne_top (underInfinityPolynomial_isMaximal F K Q) hptop
  have hinertia : 0 < Q.asIdeal.inertiaDeg ↥(infinityPolynomials F K) :=
    Ideal.inertiaDeg_pos (R := ↥(infinityPolynomials F K)) (q := Q.asIdeal)
  have hplacepos : 0 < infinityDegree F K Q := by
    rw [infinityDegree_eq_basePrimeDegreeY_mul_inertiaDeg F K Q, hdegY]
    exact Nat.mul_pos hgpos hinertia
  have hnpos : 0 < n := by rw [← hQn]; exact hplacepos
  have hglen : g.natDegree ≤ n := Nat.le_of_dvd hnpos hgdeg
  have hgS : g ∈ S := (mem_monicPolysOfDegreeDvd F).mpr ⟨hgmonic, hgdeg, hglen⟩
  have hUnder : p = infinityBaseIdeal F K g := by
    calc
      p = p'.map e.toRingHom := (infinityBaseMap_map F K p).symm
      _ = (Ideal.span {g}).map e.toRingHom := by
        rw [span_basePrimeMonicGenerator F p' hp'0]
      _ = infinityBaseIdeal F K g := rfl
  exact Set.mem_iUnion₂.mpr ⟨g, hgS, hUnder⟩

/-- 固定无穷远次数的位置集合。 -/
noncomputable def infinityPlacesOfDegree (n : ℕ) : Set (InfinityPlace F K) :=
  {Q | infinityDegree F K Q = n}

theorem finite_infinityPlacesOfDegree (n : ℕ) : (infinityPlacesOfDegree F K n).Finite :=
  finite_setOf_infinityDegree_eq F K n

noncomputable instance fintypeInfinityPlacesOfDegree (n : ℕ) :
    Fintype (infinityPlacesOfDegree F K n) :=
  (finite_infinityPlacesOfDegree F K n).fintype

@[simp]
theorem mem_infinityPlacesOfDegree {n : ℕ} {Q : InfinityPlace F K} :
    Q ∈ infinityPlacesOfDegree F K n ↔ infinityDegree F K Q = n :=
  Iff.rfl

end GeneralFunctionField
end FormalDerivativeRiemann
