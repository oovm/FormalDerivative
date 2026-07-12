import FormalDerivativeSylvester.IdealNorm
import FormalDerivativeSylvester.PerfectPolynomials

/-!
# 一般函数域 Sylvester 问题的显式合同

正亏格函数域的非主理想没有自然的多项式生成元。因此“把每个理想因子映射为
环中一个代表元再求和”不是内蕴定义，而必须额外给出代表元系统 `ρ`。
本文件把这一选择与被排除的有限位集合 `excluded` 都作为显式参数。

这里不把该选择依赖的代表元版本与理想范数版本混为一谈。范数版的
`Σ NI` 是自然数，已有任意正特征 Dedekind 整环的排除定理；代表元版的
`Σ ρ(J)` 属于环 `R`，其方程与含义取决于 `ρ`。
-/

namespace FormalDerivativeSylvester

open Ideal

noncomputable section

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- 非零理想的环中代表元系统。只要求单位理想的代表为 `1`、非零理想的代表非零；
不要求乘法性，因为一般非主理想的任意生成元选择通常不满足乘法性。 -/
structure IdealRepresentativeSystem (R : Type*) [CommRing R] where
  repr : Ideal R → R
  repr_top : repr ⊤ = 1
  repr_ne_zero : ∀ I : Ideal R, I ≠ ⊥ → repr I ≠ 0

/-- 遍历 `I` 的全部理想因子，对代表元 `ρ J` 求和。 -/
noncomputable def idealRepresentativeDivisorSum
    (ρ : IdealRepresentativeSystem R) (I : Ideal R) (hI0 : I ≠ ⊥) : R :=
  letI := idealDivisorFintype I hI0
  ∑ J : {J : Ideal R // J ∣ I}, ρ.repr J.1

/-- “奇”统一解释为避开 `excluded` 中的理想位；有理函数域的 `(T)`、`(T+1)`
只是两个具体选择。 -/
def IdealOddAwayFrom (excluded : Set (Ideal R)) (I : Ideal R) : Prop :=
  ∀ p ∈ excluded, ¬ p ∣ I

/-- 代表元版本的完全理想：非单位、避开指定位，且代表元除数和等于 `ρ I`。 -/
def IsRepresentativeOddPerfectIdeal
    (ρ : IdealRepresentativeSystem R) (excluded : Set (Ideal R))
    (I : Ideal R) (hI0 : I ≠ ⊥) : Prop :=
  I ≠ ⊤ ∧ IdealOddAwayFrom excluded I ∧
    idealRepresentativeDivisorSum ρ I hI0 = ρ.repr I

/-- 理想范数版本的奇完全理想。其完全方程是自然数方程
`Σ NJ = 2 NI`，与代表元版本不同。 -/
def IsNormOddPerfectIdeal (excluded : Set (Ideal R))
    (I : Ideal R) (hI0 : I ≠ ⊥) : Prop :=
  I ≠ ⊤ ∧ IdealOddAwayFrom excluded I ∧
    idealNormDivisorSum I hI0 = 2 * Ideal.absNorm I

/-- 范数版排除不需要“奇”条件；因此对任意被排除位集合都成立。 -/
theorem no_normOddPerfectIdeal (p : ℕ) [Fact p.Prime] [CharP R p]
    [Ring.HasFiniteQuotients R] (excluded : Set (Ideal R))
    (I : Ideal R) (hI0 : I ≠ ⊥)
    (hperfect : IsNormOddPerfectIdeal excluded I hI0) : False := by
  exact no_normPerfect_ideal p I hI0 hperfect.1 hperfect.2.2

/-- `𝔽₂[T]` 的每个理想取规范化生成元作为代表。 -/
noncomputable def f2PolynomialIdealRepresentatives :
    IdealRepresentativeSystem F2Poly where
  repr := fun I => normalize (Submodule.IsPrincipal.generator I)
  repr_top := by
    have hspan := Ideal.span_singleton_generator (⊤ : Ideal F2Poly)
    have h1 : (1 : F2Poly) ∈ Ideal.span {Submodule.IsPrincipal.generator (⊤ : Ideal F2Poly)} := by
      rw [hspan]
      exact Submodule.mem_top
    have hdvd : Submodule.IsPrincipal.generator (⊤ : Ideal F2Poly) ∣ 1 :=
      Ideal.mem_span_singleton.mp h1
    exact normalize_eq_one.mpr (isUnit_iff_dvd_one.mpr hdvd)
  repr_ne_zero := by
    intro I hI0
    intro hnorm
    have hgen0 : Submodule.IsPrincipal.generator I = 0 := normalize_eq_zero.mp hnorm
    apply hI0
    rw [← Ideal.span_singleton_generator I, hgen0]
    simp

/-- 有理函数域首站排除的两个一次素位。 -/
def f2ExcludedLinearPlaces : Set (Ideal F2Poly) :=
  {Ideal.span {Polynomial.X}, Ideal.span {Polynomial.X + 1}}

/-- 理想形式的“避开两个一次位”与 `OddAtZeroOne` 完全一致。 -/
theorem idealOddAwayFrom_f2LinearPlaces_iff (F : F2Poly) :
    IdealOddAwayFrom f2ExcludedLinearPlaces (Ideal.span {F}) ↔ OddAtZeroOne F := by
  have hX : Ideal.span {Polynomial.X} ∈ f2ExcludedLinearPlaces := by
    simp [f2ExcludedLinearPlaces]
  have hX1 : Ideal.span {Polynomial.X + 1} ∈ f2ExcludedLinearPlaces := by
    simp [f2ExcludedLinearPlaces]
  constructor
  · intro h
    constructor
    · intro hXF
      obtain ⟨G, hG⟩ := hXF
      refine h (Ideal.span {Polynomial.X}) hX ⟨Ideal.span {G}, ?_⟩
      rw [hG, Ideal.span_singleton_mul_span_singleton]
    · intro hX1F
      obtain ⟨G, hG⟩ := hX1F
      refine h (Ideal.span {Polynomial.X + 1}) hX1 ⟨Ideal.span {G}, ?_⟩
      rw [hG, Ideal.span_singleton_mul_span_singleton]
  · intro h p hp hpF
    simp only [f2ExcludedLinearPlaces, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · have hle : Ideal.span {F} ≤ Ideal.span {Polynomial.X} := by
        obtain ⟨J, hJ⟩ := hpF
        rw [hJ]
        exact Ideal.mul_le_left
      have hFmem : F ∈ Ideal.span {Polynomial.X} :=
        hle (Ideal.mem_span_singleton.mpr (dvd_refl F))
      exact h.1 (Ideal.mem_span_singleton.mp hFmem)
    · have hle : Ideal.span {F} ≤ Ideal.span {Polynomial.X + 1} := by
        obtain ⟨J, hJ⟩ := hpF
        rw [hJ]
        exact Ideal.mul_le_left
      have hFmem : F ∈ Ideal.span {Polynomial.X + 1} :=
        hle (Ideal.mem_span_singleton.mpr (dvd_refl F))
      exact h.2 (Ideal.mem_span_singleton.mp hFmem)

end

end FormalDerivativeSylvester
