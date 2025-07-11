import FormalDerivative.Algebra.FunctionFieldWronskian
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# 有理函数域的位置桥接：有限图表

Mason–Stothers 的抽象装配 `mason_of_local_bounds` 在 `K = F(X)` 上的实例化需要把
抽象位置 `FinitePlace F K` 与多项式环 `F[X]` 的素因子对应起来。本文件建立这座桥：

* `ratFuncIntegersEquiv`：有理函数域的整数环 `O_K = F[X]` 的整闭包与 `F[X]` 的
  规范同构（利用 `F[X]` 在分式域中整闭）；
* `finitePlaceOfIrreducible`：不可约多项式 `p` 对应的有限位置；
* `placeOrder_finitePlaceOfIrreducible`：多项式在该位置处的阶等于它在 `p` 处的重数；
* `multiplicity_comap_span_eq`：主理想重数沿环同构的转移（一般环上的引理）。

配合位置的乘法可加性（`placeOrder_mul`、`placeOrder_inv`），这些事实把有理函数在
有限位置处的阶完全归结为分子分母的重数运算，从而使多项式 Wronskian 的局部重数估计
（`polynomial_pow_add_sub_one_dvd_wronskian`）可以搬运到函数域语言中。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

variable (F : Type*) [Field F]

/-! ## 主理想重数沿环同构的转移 -/

/-- 主理想重数在环同构下的转移。 -/
theorem multiplicity_comap_span_eq {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (p : S) (r : R) :
    multiplicity (Ideal.comap (e : R →+* S) (Ideal.span {p})) (Ideal.span {r}) =
      multiplicity (Ideal.span {p}) (Ideal.span {e r}) := by
  classical
  have hcomap : Ideal.comap (e : R →+* S) (Ideal.span {p}) = Ideal.span {e.symm p} := by
    have h := Ideal.map_symm (f := e) (I := Ideal.span {p})
    rw [Ideal.map_span, Set.image_singleton] at h
    exact h.symm
  rw [hcomap, Ideal.multiplicity_span_eq_multiplicity,
    Ideal.multiplicity_span_eq_multiplicity]
  have hmap := multiplicity_map_eq e (a := e.symm p) (b := r)
  rw [RingEquiv.apply_symm_apply] at hmap
  exact hmap.symm

/-! ## 整数环 ≅ 多项式环 -/

theorem ratFuncIntegers_algebraMap_injective :
    Function.Injective (algebraMap (Polynomial F) (ringOfIntegers F (RatFunc F))) := by
  intro a b h
  apply IsFractionRing.injective (Polynomial F) (RatFunc F)
  have h' := congrArg (algebraMap (ringOfIntegers F (RatFunc F)) (RatFunc F)) h
  rwa [← IsScalarTower.algebraMap_apply (Polynomial F) (ringOfIntegers F (RatFunc F))
    (RatFunc F)] at h'

theorem ratFuncIntegers_algebraMap_surjective :
    Function.Surjective (algebraMap (Polynomial F) (ringOfIntegers F (RatFunc F))) := by
  intro y
  have hy : IsIntegral (Polynomial F) (y : RatFunc F) := y.2
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy
  refine ⟨f, ?_⟩
  apply Subtype.ext
  change algebraMap (ringOfIntegers F (RatFunc F)) (RatFunc F)
    (algebraMap (Polynomial F) (ringOfIntegers F (RatFunc F)) f) = (y : RatFunc F)
  rw [← IsScalarTower.algebraMap_apply (Polynomial F) (ringOfIntegers F (RatFunc F)) (RatFunc F)]
  exact hf

/-- 有理函数域的整数环与多项式环的规范同构。 -/
noncomputable def ratFuncIntegersEquiv :
    ringOfIntegers F (RatFunc F) ≃+* Polynomial F :=
  (RingEquiv.ofBijective (algebraMap (Polynomial F) (ringOfIntegers F (RatFunc F)))
    ⟨ratFuncIntegers_algebraMap_injective F, ratFuncIntegers_algebraMap_surjective F⟩).symm

@[simp]
theorem ratFuncIntegersEquiv_algebraMap (f : Polynomial F) :
    ratFuncIntegersEquiv F
      (algebraMap (Polynomial F) (ringOfIntegers F (RatFunc F)) f) = f :=
  (RingEquiv.ofBijective _ _).symm_apply_apply f

/-- 不可约多项式对应的有限位置。 -/
noncomputable def finitePlaceOfIrreducible (p : Polynomial F) (hp : Irreducible p) :
    FinitePlace F (RatFunc F) where
  asIdeal := Ideal.comap (ratFuncIntegersEquiv F).toRingHom (Ideal.span {p})
  isPrime := by
    have hp' : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    haveI : (Ideal.span {p}).IsPrime := Ideal.isPrime_span_singleton_of_prime hp'
    exact Ideal.IsPrime.comap (ratFuncIntegersEquiv F).toRingHom
  ne_bot := by
    intro hbot
    have hb : Ideal.span ({p} : Set (Polynomial F)) = ⊥ :=
      Ideal.eq_bot_of_comap_eq_bot' (ratFuncIntegersEquiv F).surjective hbot
    rw [Ideal.span_singleton_eq_bot] at hb
    exact hp.ne_zero hb

/-- **有限位置处的阶等于重数**：多项式 `f` 在 `p` 对应的位置处的阶是 `mult_p f`。 -/
theorem placeOrder_finitePlaceOfIrreducible {p : Polynomial F} (hp : Irreducible p)
    {f : Polynomial F} (hf : f ≠ 0) :
    placeOrder F (RatFunc F) (finitePlaceOfIrreducible F p hp)
        (algebraMap (Polynomial F) (RatFunc F) f) = (multiplicity p f : ℤ) := by
  have hr : algebraMap (Polynomial F) (ringOfIntegers F (RatFunc F)) f ≠ 0 := by
    intro h
    exact hf ((ratFuncIntegers_algebraMap_injective F) (by rw [h, map_zero]))
  rw [IsScalarTower.algebraMap_apply (Polynomial F) (ringOfIntegers F (RatFunc F))
    (RatFunc F)]
  rw [placeOrder_algebraMap_eq_multiplicity F (RatFunc F)
    (finitePlaceOfIrreducible F p hp) hr]
  simp only [finitePlaceOfIrreducible, RingEquiv.toRingHom_eq_coe]
  rw [multiplicity_comap_span_eq (ratFuncIntegersEquiv F) p,
    Ideal.multiplicity_span_eq_multiplicity, ratFuncIntegersEquiv_algebraMap]

end

end FormalDerivative
