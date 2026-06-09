module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# 二元奇完全多项式：定义与平方形

首一因子的和取遍所有同时满足 `Monic` 与 `D ∣ F` 的多项式。
“奇”按文献定义为 `T` 与 `T + 1` 都不整除 `F`，而不是整数意义的次数或系数奇偶。

本文件只处理 `𝔽₂[T]`。一般整体函数域没有在这里被等同于这个特例。
-/

@[expose] public section

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 二元多项式环。 -/
abbrev F2Poly := Polynomial (ZMod 2)

/-- `F` 的首一因子类型。 -/
abbrev MonicDivisor (F : F2Poly) := {D : F2Poly // D.Monic ∧ D ∣ F}

/-- 首一因子的唯一有限实例构造。求和、计数与对合都复用它，避免不同实例的 `univ` 不一致。 -/
@[instance_reducible]
noncomputable def monicDivisorFintype (F : F2Poly) (hF : F ≠ 0) :
    Fintype (MonicDivisor F) :=
  Polynomial.fintypeSubtypeMonicDvd F hF

/-- 所有首一因子的多项式和，包括 `1` 与 `F`。 -/
noncomputable def monicDivisorSum (F : F2Poly) (hF : F ≠ 0) : F2Poly :=
  letI := monicDivisorFintype F hF
  ∑ D : MonicDivisor F, D.1

/-- `T` 与 `T + 1` 都不是因子。 -/
def OddAtZeroOne (F : F2Poly) : Prop :=
  ¬(X : F2Poly) ∣ F ∧ ¬(X + 1 : F2Poly) ∣ F

/-- 文献中的非常数首一奇完全多项式。 -/
structure OddPerfectPolynomial (F : F2Poly) (hF : F ≠ 0) : Prop where
  monic : F.Monic
  nonconstant : F.natDegree ≠ 0
  perfect : monicDivisorSum F hF = F
  odd : OddAtZeroOne F

/-- 二元奇完全多项式的全称不存在命题。它仍是开放问题，不是已证定理。 -/
def F2OddPerfectPolynomialConjecture : Prop :=
  ∀ (F : F2Poly) (hF : F ≠ 0), ¬OddPerfectPolynomial F hF

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hv := a.val_lt
  have hval : a.val = 0 ∨ a.val = 1 := by omega
  rcases hval with hval | hval
  · left
    rw [← ZMod.natCast_zmod_val a, hval]
    rfl
  · right
    rw [← ZMod.natCast_zmod_val a, hval]
    rfl

/-- 奇条件在零处的取值形式。 -/
theorem eval_zero_eq_one_of_odd {F : F2Poly} (h : OddAtZeroOne F) : F.eval 0 = 1 := by
  have hne : F.eval 0 ≠ 0 := by
    intro hz
    exact h.1 (by simpa using Polynomial.dvd_iff_isRoot.mpr hz)
  rcases zmod2_eq_zero_or_one (F.eval 0) with hz | h1
  · exact (hne hz).elim
  · exact h1

/-- 奇多项式的每个因子仍在零处非零。 -/
theorem eval_zero_eq_one_of_dvd_odd {F D : F2Poly} (hF : OddAtZeroOne F) (hD : D ∣ F) :
    D.eval 0 = 1 := by
  have hne : D.eval 0 ≠ 0 := by
    intro hz
    have hX : (X : F2Poly) ∣ D := by
      simpa using Polynomial.dvd_iff_isRoot.mpr hz
    exact hF.1 (dvd_trans hX hD)
  rcases zmod2_eq_zero_or_one (D.eval 0) with hz | h1
  · exact (hne hz).elim
  · exact h1

section Square

variable {F : F2Poly} {hF : F ≠ 0}

private theorem divisor_mul_complement (D : MonicDivisor F) (_hM : F.Monic) :
    let E := F / D.1
    D.1 * E = F := by
  exact EuclideanDomain.mul_div_cancel' D.2.1.ne_zero D.2.2

theorem complement_monic (D : MonicDivisor F) (hM : F.Monic) :
    (F / D.1).Monic := by
  apply D.2.1.of_mul_monic_left
  rw [divisor_mul_complement D hM]
  exact hM

/-- 首一因子的互补因子 `F / D`。 -/
noncomputable def complement (hM : F.Monic) (D : MonicDivisor F) : MonicDivisor F :=
  ⟨F / D.1, complement_monic D hM, by
    refine ⟨D.1, ?_⟩
    rw [eq_comm, mul_comm]
    exact divisor_mul_complement D hM⟩

private theorem complement_spec (hM : F.Monic) (D : MonicDivisor F) :
    D.1 * (complement hM D).1 = F :=
  divisor_mul_complement D hM

private theorem complement_involutive (hM : F.Monic) : Function.Involutive (complement hM) := by
  intro D
  apply Subtype.ext
  have hE : (complement hM D).1 ≠ 0 := (complement hM D).2.1.ne_zero
  have h1 := complement_spec hM D
  have h2 := complement_spec hM (complement hM D)
  apply mul_left_cancel₀ hE
  calc
    (complement hM D).1 * (complement hM (complement hM D)).1 = F := h2
    _ = D.1 * (complement hM D).1 := h1.symm
    _ = (complement hM D).1 * D.1 := mul_comm _ _

/-- **平方形。** 奇完全多项式的首一因子数为奇数；除数互补对合因此有不动点 `D`，
且 `D² = F`。这里只用 `T ∤ F`，`T + 1` 留到后续指数分析。 -/
theorem oddPerfect_exists_square_root (hP : OddPerfectPolynomial F hF) :
    ∃ D : F2Poly, D.Monic ∧ F = D ^ 2 := by
  classical
  letI := monicDivisorFintype F hF
  have heval : (monicDivisorSum F hF).eval 0 =
      (Fintype.card (MonicDivisor F) : ZMod 2) := by
    change (Polynomial.evalRingHom (0 : ZMod 2)) (monicDivisorSum F hF) = _
    unfold monicDivisorSum
    rw [map_sum]
    calc
      ∑ D : MonicDivisor F, Polynomial.evalRingHom (0 : ZMod 2) D.1 =
          ∑ _D : MonicDivisor F, (1 : ZMod 2) := by
        apply Finset.sum_congr rfl
        intro D _
        exact eval_zero_eq_one_of_dvd_odd hP.odd D.2.2
      _ = Fintype.card (MonicDivisor F) := by simp
  have hperfect_eval : (monicDivisorSum F hF).eval 0 = F.eval 0 :=
    congrArg (fun P : F2Poly => P.eval 0) hP.perfect
  have hcard_cast : (Fintype.card (MonicDivisor F) : ZMod 2) = 1 := by
    calc
      (Fintype.card (MonicDivisor F) : ZMod 2) = (monicDivisorSum F hF).eval 0 := heval.symm
      _ = F.eval 0 := hperfect_eval
      _ = 1 := eval_zero_eq_one_of_odd hP.odd
  have hodd : Odd (Fintype.card (MonicDivisor F)) :=
    ZMod.natCast_eq_one_iff_odd.mp hcard_cast
  have hnotdiv : ¬2 ∣ Fintype.card (MonicDivisor F) := by
    intro hdiv
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdiv)) hodd
  let f := complement hP.monic
  let σ : Equiv.Perm (MonicDivisor F) :=
    { toFun := f
      invFun := f
      left_inv := complement_involutive hP.monic
      right_inv := complement_involutive hP.monic }
  have hσ2 : σ ^ (2 ^ 1) = 1 := by
    rw [pow_one]
    apply Equiv.ext
    intro D
    exact complement_involutive hP.monic D
  obtain ⟨D, hD⟩ := Equiv.Perm.exists_fixed_point_of_prime
    (p := 2) (n := 1) hnotdiv (σ := σ) hσ2
  have hfixed : complement hP.monic D = D := hD
  have hsq : D.1 * D.1 = F := by
    have hspec := complement_spec hP.monic D
    change D.1 * (complement hP.monic D).1 = F at hspec
    rw [hfixed] at hspec
    exact hspec
  refine ⟨D.1, D.2.1, ?_⟩
  exact hsq.symm.trans (pow_two D.1).symm

end Square

end

end FormalDerivativeSylvester
