import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.NumberTheory.NumberField.Basic
import FormalDerivativeParity.Problems.PowerRecoveryCriterion
import Mathlib.Tactic

/-!
# 分式理想上的精确幂判据（任意数域）

上一模块 `PowerRecoveryCriterion` 在 Dedekind 整环的**整理想**上给出了
“候选根理想 → 主性 → 单位”的判据。本模块把它提升到**分式理想**，
从而直接适用于任意数域 `K` 的 `K^×`：

对非零 `x : K` 与正整数 `n`，若每个高度一素位 `v` 的读数
`count K v (x)` 都被 `n` 整除，就定义唯一候选分式理想

    J = ∏ᶠ v, v ^ (count K v (x) / n).

`rootFracIdeal_pow` 证明 `J ^ n = (x)`；`rootFracIdeal_unique` 证明任何
`n` 次根分式理想都等于 `J`。于是

    x 是 K 中的 n 次幂
      ⟺ J 是主分式理想 (y)
        且单位 x / y ^ n 属于 (𝓞 K)ˣ 且本身是 (𝓞 K)ˣ 中的 n 次幂。

这正是“局部重数、理想类、单位”三步。`Q(√-5)` 的类群障碍与 `Q` 中 `-1`
的单位障碍见 `PowerRecoveryCriterion`；本模块只负责乘法侧的分式理想版本。
-/

namespace FormalDerivativeParity

open IsDedekindDomain Function
open scoped BigOperators nonZeroDivisors NumberField

section FractionalCriterion

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
variable {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

/-- 由全部局部重数构造的候选 `n` 次根分式理想。 -/
noncomputable def rootFracIdeal (x : K) (n : ℕ) : FractionalIdeal A⁰ K :=
  ∏ᶠ v : HeightOneSpectrum A,
    (v.asIdeal : FractionalIdeal A⁰ K) ^
      (FractionalIdeal.count K v (FractionalIdeal.spanSingleton A⁰ x) / (n : ℤ))

/-- 全部重数被 `n` 整除时，候选根分式理想的 `n` 次幂恰为 `(x)`。 -/
theorem rootFracIdeal_pow {x : K} (hx : x ≠ 0) {n : ℕ}
    (hdiv : ∀ v : HeightOneSpectrum A,
      (n : ℤ) ∣ FractionalIdeal.count K v (FractionalIdeal.spanSingleton A⁰ x)) :
    rootFracIdeal (A := A) (K := K) x n ^ n
      = FractionalIdeal.spanSingleton A⁰ x := by
  classical
  have hx' : FractionalIdeal.spanSingleton A⁰ x ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx
  let e : HeightOneSpectrum A → ℤ := fun v =>
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton A⁰ x)
  have hfin : {v : HeightOneSpectrum A | e v ≠ 0}.Finite := by
    simpa [e] using Filter.eventually_cofinite.mp
      (FractionalIdeal.finite_factors (FractionalIdeal.spanSingleton A⁰ x))
  let S : Finset (HeightOneSpectrum A) := hfin.toFinset
  have hmemS : ∀ v, e v ≠ 0 → v ∈ S := by
    intro v hv
    exact hfin.mem_toFinset.mpr hv
  have hsupp : mulSupport (fun v : HeightOneSpectrum A =>
      (v.asIdeal : FractionalIdeal A⁰ K) ^ (e v / (n : ℤ))) ⊆ ↑S := by
    intro v hv
    apply hmemS
    intro h0
    apply hv
    simp [h0]
  have hsupp' : mulSupport (fun v : HeightOneSpectrum A =>
      (v.asIdeal : FractionalIdeal A⁰ K) ^ e v) ⊆ ↑S := by
    intro v hv
    apply hmemS
    intro h0
    apply hv
    simp [h0]
  have hroot_eq : rootFracIdeal (A := A) (K := K) x n
      = ∏ v ∈ S, (v.asIdeal : FractionalIdeal A⁰ K) ^ (e v / (n : ℤ)) := by
    unfold rootFracIdeal
    exact finprod_eq_finsetProd_of_mulSupport_subset _ hsupp
  rw [hroot_eq, ← Finset.prod_pow]
  trans ∏ v ∈ S, (v.asIdeal : FractionalIdeal A⁰ K) ^ e v
  · apply Finset.prod_congr rfl
    intro v _
    rw [← zpow_natCast (n := n), ← zpow_mul]
    congr 1
    exact Int.ediv_mul_cancel (hdiv v)
  · rw [← finprod_eq_finsetProd_of_mulSupport_subset
      (f := fun v : HeightOneSpectrum A => (v.asIdeal : FractionalIdeal A⁰ K) ^ e v)
      (s := S) hsupp']
    exact FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K) hx'

/-- 候选根分式理想是唯一的 `n` 次根。 -/
theorem rootFracIdeal_unique {x : K} (hx : x ≠ 0) {n : ℕ} (hn : 0 < n)
    (hdiv : ∀ v : HeightOneSpectrum A,
      (n : ℤ) ∣ FractionalIdeal.count K v (FractionalIdeal.spanSingleton A⁰ x))
    {J : FractionalIdeal A⁰ K} (hJ : J ^ n = FractionalIdeal.spanSingleton A⁰ x) :
    J = rootFracIdeal (A := A) (K := K) x n := by
  have hx' : FractionalIdeal.spanSingleton A⁰ x ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx
  have hroot : rootFracIdeal (A := A) (K := K) x n ^ n
      = FractionalIdeal.spanSingleton A⁰ x := rootFracIdeal_pow hx hdiv
  have hzero : (0 : FractionalIdeal A⁰ K) ^ n = 0 := zero_pow hn.ne'
  have hJn : J ≠ 0 := by
    intro h0
    rw [h0, hzero] at hJ
    exact hx' hJ.symm
  have hrootn : rootFracIdeal (A := A) (K := K) x n ≠ 0 := by
    intro h0
    rw [h0, hzero] at hroot
    exact hx' hroot.symm
  have hcount : ∀ v : HeightOneSpectrum A,
      FractionalIdeal.count K v J
        = FractionalIdeal.count K v (rootFracIdeal (A := A) (K := K) x n) := by
    intro v
    have h1 : FractionalIdeal.count K v (J ^ n) = n * FractionalIdeal.count K v J :=
      FractionalIdeal.count_pow K v n J
    have h2 : FractionalIdeal.count K v (rootFracIdeal (A := A) (K := K) x n ^ n)
        = n * FractionalIdeal.count K v (rootFracIdeal (A := A) (K := K) x n) :=
      FractionalIdeal.count_pow K v n _
    have h3 : FractionalIdeal.count K v (J ^ n)
        = FractionalIdeal.count K v (rootFracIdeal (A := A) (K := K) x n ^ n) := by
      rw [hJ, hroot]
    rw [h1, h2] at h3
    exact mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0) h3
  calc J = ∏ᶠ v : HeightOneSpectrum A,
        (v.asIdeal : FractionalIdeal A⁰ K) ^ FractionalIdeal.count K v J :=
        (FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K) hJn).symm
    _ = ∏ᶠ v : HeightOneSpectrum A,
        (v.asIdeal : FractionalIdeal A⁰ K) ^
          FractionalIdeal.count K v (rootFracIdeal (A := A) (K := K) x n) := by
        apply finprod_congr
        intro v
        rw [hcount v]
    _ = rootFracIdeal (A := A) (K := K) x n :=
        FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K) hrootn

/-- **分式理想的精确幂判据**。 -/
theorem isKthPower_iff_rootFracIdeal_principal_and_unit {x : K} (hx : x ≠ 0)
    {n : ℕ} (hn : 0 < n)
    (hdiv : ∀ v : HeightOneSpectrum A,
      (n : ℤ) ∣ FractionalIdeal.count K v (FractionalIdeal.spanSingleton A⁰ x)) :
    (∃ z : K, x = z ^ n) ↔
      ∃ y : K,
        rootFracIdeal (A := A) (K := K) x n = FractionalIdeal.spanSingleton A⁰ y ∧
        ∃ u : Aˣ, algebraMap A K (u : A) = x / y ^ n ∧
          ∃ w : Aˣ, algebraMap A K (u : A) = (algebraMap A K (w : A)) ^ n := by
  constructor
  · rintro ⟨z, rfl⟩
    have hz : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hx
      exact hx rfl
    have hspan : (FractionalIdeal.spanSingleton A⁰ z) ^ n
        = FractionalIdeal.spanSingleton A⁰ (z ^ n) := (map_pow _ z n).symm
    have hroot : rootFracIdeal (A := A) (K := K) (z ^ n) n
        = FractionalIdeal.spanSingleton A⁰ z := by
      symm
      exact rootFracIdeal_unique (x := z ^ n) (pow_ne_zero n hz) hn hdiv hspan
    refine ⟨z, hroot, (1 : Aˣ), ?_, (1 : Aˣ), ?_⟩
    · simp [div_self (pow_ne_zero n hz)]
    · simp
  · rintro ⟨y, hroot, u, hu, w, hw⟩
    have hx' : FractionalIdeal.spanSingleton A⁰ x ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx
    have hrootn : rootFracIdeal (A := A) (K := K) x n ≠ 0 := by
      have hroot' : rootFracIdeal (A := A) (K := K) x n ^ n
          = FractionalIdeal.spanSingleton A⁰ x := rootFracIdeal_pow hx hdiv
      intro h0
      rw [h0, zero_pow hn.ne'] at hroot'
      exact hx' hroot'.symm
    have hy : y ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hroot
      exact hrootn hroot
    have hu' : x = algebraMap A K (u : A) * y ^ n := by
      rw [hu]
      exact (div_mul_cancel₀ x (pow_ne_zero n hy)).symm
    refine ⟨algebraMap A K (w : A) * y, ?_⟩
    calc x = algebraMap A K (u : A) * y ^ n := hu'
      _ = (algebraMap A K (w : A)) ^ n * y ^ n := by rw [hw]
      _ = (algebraMap A K (w : A) * y) ^ n := (mul_pow _ _ _).symm

end FractionalCriterion

section NumberFieldVersion

variable (K : Type*) [Field K] [NumberField K]

/-- 任意数域的幂判据：`x : K^×` 是 `n` 次幂当且仅当候选根分式理想主，
且剩余单位是 `(𝓞 K)ˣ` 中的 `n` 次幂。 -/
theorem numberField_isKthPower_iff_rootFracIdeal_principal_and_unit {x : K} (hx : x ≠ 0)
    {n : ℕ} (hn : 0 < n)
    (hdiv : ∀ v : HeightOneSpectrum (𝓞 K), (n : ℤ) ∣
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x)) :
    (∃ z : K, x = z ^ n) ↔
      ∃ y : K,
        rootFracIdeal (A := 𝓞 K) (K := K) x n
          = FractionalIdeal.spanSingleton (𝓞 K)⁰ y ∧
        ∃ u : (𝓞 K)ˣ, algebraMap (𝓞 K) K (u : 𝓞 K) = x / y ^ n ∧
          ∃ w : (𝓞 K)ˣ, algebraMap (𝓞 K) K (u : 𝓞 K)
            = (algebraMap (𝓞 K) K (w : 𝓞 K)) ^ n :=
  isKthPower_iff_rootFracIdeal_principal_and_unit (A := 𝓞 K) (K := K) hx hn hdiv

end NumberFieldVersion

end FormalDerivativeParity
