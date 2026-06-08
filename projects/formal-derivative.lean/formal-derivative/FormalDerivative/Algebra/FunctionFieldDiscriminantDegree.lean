import FormalDerivative.Algebra.FunctionFieldLatticeIndex
import FormalDerivative.Algebra.FunctionFieldIdealQuotientDegree
import Mathlib.RingTheory.DedekindDomain.Factorization

namespace FormalDerivative

noncomputable section

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField Module

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι F[X] (ringOfIntegers F K))

local instance functionFieldDiscDegreePolynomialIntegersTower :
    IsScalarTower F F[X] (ringOfIntegers F K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

local instance functionFieldDiscDegreeIntegersKTower :
    IsScalarTower F (ringOfIntegers F K) K := by
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  rw [show algebraMap F (ringOfIntegers F K) c =
      algebraMap F[X] (ringOfIntegers F K) (algebraMap F F[X] c) from rfl,
    ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K (algebraMap F F[X] c),
    ← IsScalarTower.algebraMap_apply F F[X] K c]

theorem finrank_differentInverse_quotient_eq_differentIdeal_quotient :
    Module.finrank F
        (differentInverseA F K ⧸ integralInDifferentInverse F K) =
      Module.finrank F
        (ringOfIntegers F K ⧸ differentIdeal F[X] (ringOfIntegers F K)) := by
  let B := ringOfIntegers F K
  let D : Ideal B := differentIdeal F[X] B
  let Df : FractionalIdeal B⁰ K := D
  let Di : FractionalIdeal B⁰ K := Df⁻¹
  have hD0 : Df ≠ 0 := by
    rw [FractionalIdeal.coeIdeal_ne_zero' (by simp)]
    exact differentIdeal_ne_bot' F K
  have h1inv : (1 : FractionalIdeal B⁰ K) ≤ Di := by
    have h := (FractionalIdeal.le_inv_comm (A := B) (K := K)
      (I := Df) (J := 1) hD0
      (one_ne_zero : (1 : FractionalIdeal B⁰ K) ≠ 0)).mp
        (by simpa using (FractionalIdeal.coeIdeal_le_one (I := D) : Df ≤ 1))
    simpa [Di] using h
  have hH : (1 : FractionalIdeal B⁰ K) * 1 = Di * Df := by
    rw [one_mul, mul_comm, mul_inv_cancel₀ hD0]
  let e := FractionalIdeal.quotientEquiv (R := B) (K := K)
    1 Df Di 1 hH FractionalIdeal.coeIdeal_le_one h1inv one_ne_zero one_ne_zero
  let M1 : Submodule B K := (1 : FractionalIdeal B⁰ K)
  let qD : Submodule B M1 := (Df : Submodule B K).comap M1.subtype
  let p : Submodule B K := (Di : Submodule B K)
  let q1 : Submodule B p :=
    ((1 : FractionalIdeal B⁰ K) : Submodule B K).comap p.subtype
  have hefin := (e.restrictScalars F).finrank_eq
  have hefin' : Module.finrank F (M1 ⧸ qD) = Module.finrank F (p ⧸ q1) := hefin

  let f : B →ₗ[B] K := Algebra.linearMap B K
  have hf : Function.Injective f := FaithfulSMul.algebraMap_injective B K
  let e0 : B ≃ₗ[B] f.range := LinearEquiv.ofInjective f hf
  have hrange : f.range = M1 :=
    Submodule.one_eq_range.symm.trans FractionalIdeal.coeToSubmodule_one.symm
  let eB : B ≃ₗ[B] M1 := e0.trans (LinearEquiv.ofEq f.range M1 hrange)
  have hmapD : Submodule.map (eB : B →ₗ[B] M1) D = qD := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change algebraMap B K x ∈ (Df : Submodule B K)
      exact (FractionalIdeal.mem_coeIdeal B⁰).mpr ⟨x, hx, rfl⟩
    · intro hy
      have hy' : (y : K) ∈ (Df : Submodule B K) := hy
      obtain ⟨x, hx, hxy⟩ := (FractionalIdeal.mem_coeIdeal B⁰).mp hy'
      refine ⟨x, hx, ?_⟩
      apply Subtype.ext
      change algebraMap B K x = (y : K)
      exact hxy
  let eLeftQ := Submodule.Quotient.equiv D qD eB hmapD
  have hdimLeft : Module.finrank F (B ⧸ D) = Module.finrank F (M1 ⧸ qD) :=
    (eLeftQ.restrictScalars F).finrank_eq

  let q1r : Submodule F[X] p := q1.restrictScalars F[X]
  let eRestr : (p ⧸ q1r) ≃ₗ[F[X]] (p ⧸ q1) :=
    Submodule.Quotient.restrictScalarsEquiv F[X] q1
  have hdimRight1 : Module.finrank F (p ⧸ q1r) = Module.finrank F (p ⧸ q1) :=
    (eRestr.restrictScalars F).finrank_eq

  let pA : Submodule F[X] K := p.restrictScalars F[X]
  let qA : Submodule F[X] pA :=
    (((1 : FractionalIdeal B⁰ K) : Submodule B K).restrictScalars F[X]).comap pA.subtype
  let eDA : pA ≃ₗ[B] p := Submodule.restrictScalarsEquiv F[X] B K p
  have hmapA : Submodule.map (eDA.restrictScalars F[X] : pA →ₗ[F[X]] p) qA = q1r := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      refine ⟨eDA.symm y, hy, ?_⟩
      exact eDA.apply_symm_apply y
  let eRightQ := Submodule.Quotient.equiv qA q1r (eDA.restrictScalars F[X]) hmapA
  have hdimRight2 : Module.finrank F (pA ⧸ qA) = Module.finrank F (p ⧸ q1r) :=
    (eRightQ.restrictScalars F).finrank_eq

  have hfinal : Module.finrank F (pA ⧸ qA) = Module.finrank F (B ⧸ D) :=
    hdimRight2.trans (hdimRight1.trans hefin'.symm) |>.trans hdimLeft.symm
  have hone : ((1 : FractionalIdeal B⁰ K) : Submodule B K) = 1 :=
    FractionalIdeal.coeToSubmodule_one
  have hqA : qA = ((1 : Submodule B K).restrictScalars F[X]).comap pA.subtype := by
    simp only [qA, hone]
  rw [hqA] at hfinal
  convert hfinal using 2 <;> simp only [differentInverseA, integralInDifferentInverse,
    pA, p, Di, Df, D, B] <;> rfl

/-- **判别式次数桥（自然数形式）**：任意整基的判别式次数等于 `B/𝔇` 的 `F`-维数。 -/
theorem finrank_differentIdeal_quotient_eq_natDegree_discA :
    Module.finrank F
        (ringOfIntegers F K ⧸ differentIdeal F[X] (ringOfIntegers F K)) =
      (discA F K ι b).natDegree :=
  (finrank_differentInverse_quotient_eq_differentIdeal_quotient F K).symm.trans
    (finrank_differentInverse_quotient_eq_natDegree_discA F K ι b)

/-- **有限图次数桥（整数形式）**：`discA.natDegree` 等于分歧除子的全次数。 -/
theorem natCast_natDegree_discA_eq_fullDivisorDegree_differentDivisor :
    ((discA F K ι b).natDegree : ℤ) =
      fullDivisorDegree F K (differentDivisor F K) := by
  calc
    ((discA F K ι b).natDegree : ℤ) =
        (Module.finrank F
          (ringOfIntegers F K ⧸ differentIdeal F[X] (ringOfIntegers F K)) : ℤ) := by
      rw [finrank_differentIdeal_quotient_eq_natDegree_discA F K ι b]
    _ = fullDivisorDegree F K (differentDivisor F K) :=
      finrank_differentIdeal_quotient_eq_fullDivisorDegree F K

/-- 任务主接口的整数形式别名。 -/
theorem natDegree_discA_eq_fullDivisorDegree_differentDivisor :
    ((discA F K ι b).natDegree : ℤ) =
      fullDivisorDegree F K (differentDivisor F K) :=
  natCast_natDegree_discA_eq_fullDivisorDegree_differentDivisor F K ι b

/-- 整数形式的反向写法：分歧除子次数等于判别式次数的自然数嵌入。 -/
theorem fullDivisorDegree_differentDivisor_eq_natCast_natDegree_discA :
    fullDivisorDegree F K (differentDivisor F K) =
      ((discA F K ι b).natDegree : ℤ) :=
  (natCast_natDegree_discA_eq_fullDivisorDegree_differentDivisor F K ι b).symm

/-- **有限图次数桥（`toNat` 形式）**：把整数次数写成自然数后与判别式次数相同。 -/
theorem natDegree_discA_eq_fullDivisorDegree_toNat :
    (discA F K ι b).natDegree =
      (fullDivisorDegree F K (differentDivisor F K)).toNat := by
  rw [← natCast_natDegree_discA_eq_fullDivisorDegree_differentDivisor F K ι b,
    Int.toNat_natCast]

/-- `toNat` 形式的反向写法。 -/
theorem fullDivisorDegree_toNat_eq_natDegree_discA :
    (fullDivisorDegree F K (differentDivisor F K)).toNat =
      (discA F K ι b).natDegree :=
  (natDegree_discA_eq_fullDivisorDegree_toNat F K ι b).symm

end

end FormalDerivative
