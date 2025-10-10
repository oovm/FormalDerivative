import FormalDerivative.Algebra.FunctionFieldIntegralGenerator
import FormalDerivative.Algebra.FunctionFieldMonogenicLocal

/-!
# conductor 除子与分歧重数的加性分解（导子化路线第六块续）

去单原素假设的核心代数是 Mathlib 的

`conductor F[X] θ * differentIdeal F[X] O_K = (aeval θ (minpoly F[X] θ)')`，

它对任意有限可分函数域 `K/F(X)` 与任意整本原元 `θ` 成立，不需要整数环单原素。
本文件把这条等式翻译成逐位置的重数加性：

`v_P(𝔇) + v_P(𝔠) = ord_P(m'(θ))`。

由此可以定义 conductor 除子，并在后续文件中把导数局部界中的分歧重数
替换为“分歧重数 + conductor 重数”，从而对任意有限可分函数域完成装配。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 800000

/-- `θ` 的 conductor 非零：由 `exists_mem_conductor_ne_zero` 直接得到。 -/
theorem conductor_ne_bot (θ : ringOfIntegers F K)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤) :
    conductor F[X] θ ≠ ⊥ := by
  obtain ⟨c, hc0, hc⟩ := exists_mem_conductor_ne_zero F K θ hmono
  intro h
  rw [h] at hc
  exact hc0 (by simpa using hc)

/-- 有限位置在 conductor 中的重数。 -/
noncomputable def conductorExponent (θ : ringOfIntegers F K) (P : FinitePlace F K) : ℕ :=
  multiplicity P.asIdeal (conductor F[X] θ)

/-- conductor 作为除子：有限位置取 conductor 重数，无穷远位置取零。 -/
noncomputable def conductorDivisor (θ : ringOfIntegers F K)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤) : Place F K →₀ ℤ :=
  Finsupp.ofSupportFinite
    (fun P => match P with
      | Sum.inl P => (conductorExponent F K θ P : ℤ)
      | Sum.inr _ => 0)
    (by
      have hfin : {Q : FinitePlace F K | conductorExponent F K θ Q ≠ 0}.Finite := by
        refine Set.Finite.subset
          (Ideal.finite_factors (conductor_ne_bot F K θ hmono)) ?_
        intro Q hQ
        exact dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hQ)
      refine Set.Finite.subset (Set.Finite.image Sum.inl hfin) ?_
      intro P hP
      rcases P with Q | Q
      · refine Set.mem_image_of_mem Sum.inl ?_
        simpa [Function.support] using hP
      · simp at hP)

@[simp]
theorem conductorDivisor_inl (θ : ringOfIntegers F K)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤) (P : FinitePlace F K) :
    conductorDivisor F K θ hmono (Sum.inl P) = (conductorExponent F K θ P : ℤ) :=
  congrFun Finsupp.ofSupportFinite_coe (Sum.inl P)

@[simp]
theorem conductorDivisor_inr (θ : ringOfIntegers F K)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤) (P : InfinityPlace F K) :
    conductorDivisor F K θ hmono (Sum.inr P) = 0 :=
  congrFun Finsupp.ofSupportFinite_coe (Sum.inr P)

/-- **重数加性分解**：`v_P(𝔇) + v_P(𝔠) = ord_P(m'(θ))`。

这是 `conductor_mul_differentIdeal` 逐位置取重数的直接翻译，也是去单原素后
导数局部界唯一需要替换的输入。 -/
theorem differentExponent_add_conductorExponent_eq_placeOrder_minpoly_deriv
    (θ : ringOfIntegers F K)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤) (P : FinitePlace F K) :
    (differentExponent F K P : ℤ) + (conductorExponent F K θ P : ℤ) =
      placeOrder F K P (algebraMap (ringOfIntegers F K) K
        (Polynomial.aeval θ (minpoly F[X] θ).derivative)) := by
  classical
  have hprod : conductor F[X] θ * differentIdeal F[X] (ringOfIntegers F K) =
      Ideal.span {Polynomial.aeval θ (minpoly F[X] θ).derivative} :=
    conductor_mul_differentIdeal F[X] F⟮X⟯ K θ hmono
  set r : ringOfIntegers F K := Polynomial.aeval θ (minpoly F[X] θ).derivative with hr
  have hr0 : r ≠ 0 := by
    intro h0
    have h1 : Polynomial.aeval (θ : K) (minpoly F[X] θ).derivative = 0 := by
      rw [aeval_integers_cast]
      exact_mod_cast h0
    exact aeval_minpoly_deriv_ne_zero F K θ h1
  have hprod' : conductor F[X] θ * differentIdeal F[X] (ringOfIntegers F K) =
      Ideal.span {r} := hprod
  have hprod_ne : conductor F[X] θ * differentIdeal F[X] (ringOfIntegers F K) ≠ ⊥ := by
    rw [hprod']
    exact (Ideal.span_singleton_eq_bot).not.mpr hr0
  have hfin : FiniteMultiplicity P.asIdeal
      (conductor F[X] θ * differentIdeal F[X] (ringOfIntegers F K)) :=
    FiniteMultiplicity.of_not_isUnit (Ideal.isUnit_iff.not.mpr P.isPrime.ne_top) hprod_ne
  have hprime : Prime P.asIdeal := Ideal.prime_of_isPrime P.ne_bot P.isPrime
  have hmul := multiplicity_mul hprime hfin
  rw [hprod'] at hmul
  have hpo : placeOrder F K P (algebraMap (ringOfIntegers F K) K r) =
      (multiplicity P.asIdeal (Ideal.span {r}) : ℤ) :=
    placeOrder_algebraMap_eq_multiplicity F K P hr0
  rw [hpo, hmul]
  simp only [conductorExponent, differentExponent]
  push_cast
  ring

end

end FormalDerivative
