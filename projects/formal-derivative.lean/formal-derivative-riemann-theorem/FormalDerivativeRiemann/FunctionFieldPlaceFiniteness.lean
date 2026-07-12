import FormalDerivative.Algebra.FunctionFieldNorm
import FormalDerivative.Algebra.FunctionFieldRelNormFactorization
import FormalDerivativeRiemann.KummerEuler
import Mathlib.RingTheory.Ideal.IsPrincipal

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般函数域素位的有限纤维与次数整除（一般 ζ 基础块 S100）

`K/F_q(x)` 有限可分。每个有限位置 `Q` 下方有 `F_q[x]` 的非零素理想 `p`，
且 `deg Q = f(Q/p) · deg p`。因此固定 `deg Q=n` 时，`deg p ∣ n`，
且 `p` 来自有限个次数整除 `n` 的首一不可约多项式；`Q` 又属于 `p` 上方的
有限位置类型。这给出按次数建立 Euler 乘积所需的局部有限性。
-/

namespace FormalDerivativeRiemann
namespace GeneralFunctionField

open Polynomial IsDedekindDomain FormalDerivative Submodule.IsPrincipal
open scoped BigOperators Polynomial RatFunc nonZeroDivisors

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 下方基曲线素理想非零。 -/
theorem underPolynomial_ne_bot (Q : FinitePlace F K) :
    Q.asIdeal.under (Polynomial F) ≠ ⊥ :=
  Ideal.under_ne_bot (A := Polynomial F) Q.ne_bot

/-- 下方基曲线素理想是极大理想。 -/
theorem underPolynomial_isMaximal (Q : FinitePlace F K) :
    (Q.asIdeal.under (Polynomial F)).IsMaximal :=
  Ideal.IsMaximal.of_isMaximal_liesOver
    (p := Q.asIdeal.under (Polynomial F)) (P := Q.asIdeal)

/-- 下方素理想的生成元次数整除位置次数。 -/
theorem basePrimeDegree_dvd_placeDegree (Q : FinitePlace F K) :
    basePrimeDegree (F := F) (Q.asIdeal.under (Polynomial F)) ∣ placeDegree F K Q := by
  rw [placeDegree_eq_basePrimeDegree_mul_inertiaDeg F K Q]
  exact ⟨Q.asIdeal.inertiaDeg (Polynomial F), rfl⟩

/-- 基曲线次数整除位置次数的另一种写法。 -/
theorem placeDegree_eq_basePrimeDegree_mul (Q : FinitePlace F K) :
    placeDegree F K Q = basePrimeDegree (F := F) (Q.asIdeal.under (Polynomial F))
      * Q.asIdeal.inertiaDeg (Polynomial F) :=
  placeDegree_eq_basePrimeDegree_mul_inertiaDeg F K Q

/-- 有限位置到其理想的映射，目标是下方素理想 `p` 的有限 `primesOver` 集合。 -/
noncomputable def finitePlaceFiberToPrimesOver (p : Ideal (Polynomial F))
    {Q : FinitePlace F K} (hQ : Q.asIdeal.under (Polynomial F) = p) :
    p.primesOver (FunctionField.ringOfIntegers F K) :=
  ⟨Q.asIdeal, Q.isPrime, by rw [← hQ]; infer_instance⟩

/-- 每个下方素理想上的有限位置纤维是有限类型。 -/
noncomputable instance fintypeFiberUnder (p : Ideal (Polynomial F)) [p.IsMaximal] :
    Fintype {Q : FinitePlace F K // Q.asIdeal.under (Polynomial F) = p} := by
  classical
  let f : {Q : FinitePlace F K // Q.asIdeal.under (Polynomial F) = p}
      → p.primesOver (FunctionField.ringOfIntegers F K) :=
    fun Q => finitePlaceFiberToPrimesOver F K p Q.2
  apply Fintype.ofInjective f
  intro Q R h
  apply Subtype.ext
  apply HeightOneSpectrum.ext
  exact congrArg Subtype.val h

/-- 非零基素理想的首一规范化生成元。 -/
noncomputable def basePrimeMonicGenerator (p : Ideal (Polynomial F)) [p.IsPrincipal]
    (_hp : p ≠ ⊥) : Polynomial F :=
  normalize (generator p)

theorem basePrimeMonicGenerator_monic (p : Ideal (Polynomial F)) [p.IsPrincipal] (hp : p ≠ ⊥) :
    (basePrimeMonicGenerator F p hp).Monic := by
  apply Polynomial.monic_normalize
  intro hg0
  apply hp
  rw [← Ideal.span_singleton_generator p, hg0, Ideal.span_singleton_eq_bot]

theorem basePrimeMonicGenerator_natDegree (p : Ideal (Polynomial F)) [p.IsPrincipal] (hp : p ≠ ⊥) :
    (basePrimeMonicGenerator F p hp).natDegree = basePrimeDegree (F := F) p := by
  rw [basePrimeMonicGenerator, Polynomial.natDegree_normalize, basePrimeDegree]

theorem span_basePrimeMonicGenerator (p : Ideal (Polynomial F)) [p.IsPrincipal] (hp : p ≠ ⊥) :
    p = Ideal.span {basePrimeMonicGenerator F p hp} := by
  have hgen : Ideal.span {generator p} = p := Ideal.span_singleton_generator p
  calc
    p = Ideal.span {generator p} := hgen.symm
    _ = Ideal.span {basePrimeMonicGenerator F p hp} :=
      Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize (generator p))

/-- 次数整除 `n` 的首一多项式组成的有限集合。 -/
noncomputable def monicPolysOfDegreeDvd (n : ℕ) : Finset (Polynomial F) :=
  (Finset.range (n + 1)).biUnion fun d =>
    if d ∣ n then monicFinsetQ (k := F) d else ∅

theorem mem_monicPolysOfDegreeDvd {n : ℕ} {g : Polynomial F} :
    g ∈ monicPolysOfDegreeDvd F n ↔
      g.Monic ∧ g.natDegree ∣ n ∧ g.natDegree ≤ n := by
  rw [monicPolysOfDegreeDvd, Finset.mem_biUnion]
  constructor
  · rintro ⟨d, hd, hgd⟩
    rw [Finset.mem_range] at hd
    by_cases hdn : d ∣ n
    · rw [if_pos hdn] at hgd
      obtain ⟨hgmonic, hgdeg⟩ := mem_monicFinsetQ.mp hgd
      exact ⟨hgmonic, hgdeg ▸ hdn, hgdeg ▸ Nat.lt_succ_iff.mp hd⟩
    · rw [if_neg hdn] at hgd
      exact (Finset.notMem_empty g hgd).elim
  · rintro ⟨hgmonic, hdn, hlen⟩
    refine ⟨g.natDegree, Finset.mem_range.mpr (Nat.lt_succ_of_le hlen), ?_⟩
    rw [if_pos hdn]
    exact mem_monicFinsetQ.mpr ⟨hgmonic, rfl⟩

/-- **固定次数的有限位置只有有限多个**（集合有限性）。 -/
theorem finite_setOf_placeDegree_eq (n : ℕ) :
    {Q : FinitePlace F K | placeDegree F K Q = n}.Finite := by
  classical
  let S : Finset (Polynomial F) := monicPolysOfDegreeDvd F n
  let U : Set (FinitePlace F K) := ⋃ g ∈ (S : Set (Polynomial F)),
    {Q | Q.asIdeal.under (Polynomial F) = Ideal.span {g}}
  have hUfin : U.Finite := by
    apply Set.Finite.biUnion S.finite_toSet
    intro g hg
    have hgdeg : g.natDegree ∣ n := (mem_monicPolysOfDegreeDvd F).mp hg |>.2.1
    by_cases hg0 : g = 0
    · subst g
      have h_empty : {Q : FinitePlace F K |
          Q.asIdeal.under (Polynomial F) = Ideal.span {(0 : Polynomial F)}} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro Q hQ
        exact underPolynomial_ne_bot F K Q (by simpa using hQ)
      rw [h_empty]
      exact Set.finite_empty
    · by_cases hex : ∃ Q : FinitePlace F K, Q.asIdeal.under (Polynomial F) = Ideal.span {g}
      · obtain ⟨Q0, hQ0⟩ := hex
        haveI : (Ideal.span {g}).IsMaximal := by
          rw [← hQ0]
          exact underPolynomial_isMaximal F K Q0
        exact Set.Finite.ofFinset (Finset.univ.image fun Q :
          {Q : FinitePlace F K // Q.asIdeal.under (Polynomial F) = Ideal.span {g}} => Q.1) (by
            intro Q
            simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨Q', rfl⟩; exact Q'.2
            · intro hQ; exact ⟨⟨Q, hQ⟩, rfl⟩)
      · have h_empty : {Q : FinitePlace F K |
            Q.asIdeal.under (Polynomial F) = Ideal.span {g}} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun Q hQ => hex ⟨Q, hQ⟩
        rw [h_empty]
        exact Set.finite_empty
  refine Set.Finite.subset hUfin ?_
  intro Q hQ
  have hQn : placeDegree F K Q = n := hQ
  let p := Q.asIdeal.under (Polynomial F)
  have hp0 : p ≠ ⊥ := underPolynomial_ne_bot F K Q
  let g := basePrimeMonicGenerator F p hp0
  have hgmonic : g.Monic := basePrimeMonicGenerator_monic F p hp0
  have hgdeg : g.natDegree ∣ n := by
    rw [basePrimeMonicGenerator_natDegree]
    have hdvd := basePrimeDegree_dvd_placeDegree F K Q
    rw [hQn] at hdvd
    exact hdvd
  have hgpos : 0 < g.natDegree := by
    by_contra hdeg
    have hdeg0 : g.natDegree = 0 := Nat.eq_zero_of_not_pos hdeg
    have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hgmonic hdeg0
    have hpunit : p = ⊤ := by
      rw [span_basePrimeMonicGenerator F p hp0]
      change Ideal.span {g} = ⊤
      rw [hg1]
      simp
    exact Ideal.IsMaximal.ne_top (underPolynomial_isMaximal F K Q) hpunit
  have hinertia : 0 < Q.asIdeal.inertiaDeg (Polynomial F) :=
    Ideal.inertiaDeg_pos (R := Polynomial F) (q := Q.asIdeal)
  have hgdegp : g.natDegree = basePrimeDegree (F := F) p :=
    basePrimeMonicGenerator_natDegree F p hp0
  have hplacepos : 0 < placeDegree F K Q := by
    rw [placeDegree_eq_basePrimeDegree_mul F K Q, ← hgdegp]
    exact Nat.mul_pos hgpos hinertia
  have hnpos : 0 < n := by rw [← hQn]; exact hplacepos
  have hglen : g.natDegree ≤ n := Nat.le_of_dvd hnpos hgdeg
  have hgS : g ∈ S := (mem_monicPolysOfDegreeDvd F).mpr ⟨hgmonic, hgdeg, hglen⟩
  exact Set.mem_iUnion₂.mpr ⟨g, hgS, (span_basePrimeMonicGenerator F p hp0)⟩

/-- 固定次数有限位置的有限类型。 -/
noncomputable def placesOfDegree (n : ℕ) :
    Set (FinitePlace F K) :=
  {Q | placeDegree F K Q = n}

theorem finite_placesOfDegree (n : ℕ) : (placesOfDegree F K n).Finite :=
  finite_setOf_placeDegree_eq F K n

noncomputable instance fintypePlacesOfDegree (n : ℕ) :
    Fintype (placesOfDegree F K n) :=
  (finite_placesOfDegree F K n).fintype

@[simp]
theorem mem_placesOfDegree {n : ℕ} {Q : FinitePlace F K} :
    Q ∈ placesOfDegree F K n ↔ placeDegree F K Q = n :=
  Iff.rfl

end GeneralFunctionField
end FormalDerivativeRiemann
