import FormalDerivativeElementary.FunctionField.RiemannInequality
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Riemann–Roch 空间的有限维性（无条件）

`FunctionFieldRiemannInequality.lean` 中的 `riemannInequality` 与
`FunctionFieldRiemannRochCodim.lean` 中的 `riemannRochSpace_quotient_finrank_le`
都把 `L(D)`（以及 `L(D − P)`）的 `F`-有限维性作为显式假设。本文件证明该有限维性
对任意除子 `D` 自动成立。

证明路线：

1. **一般 Dedekind 域**：若 `0 ≤ D p`，把 `codim_finrank_le_residue` 的证明主体
   从 `0 < D p` 放松到 `0 ≤ D p`，得到商模
   `L(D) / L(D − p)` 在 `F` 上有限（不再需要两端 `L` 的有限性假设）。
   关键是把第一同构 `L(D) / ker φ ≅ range φ ≤ A ⧸ P` 与子模商对齐，
   而 `range φ` 作为有限模 `A ⧸ P` 的子空间自然有限。
2. **两图特化**：分别在 `ringOfIntegers` 与 `InfinityIntegers` 上用
   `residueFinite_inl` / `residueFinite_inr` 提供剩余域的有限性。
3. **有限位置存在性与次数正性**：整数环是 Dedekind 域且不是域，故存在非零极大
   理想；商是域因而非平凡，于是 `placeDegree` 为正。
4. **`L(0)` 有限维**：取 `D₀ = −P₀`，其真实次数为负，故 `L(D₀) = ⊥`；
   由 1 的商有限性（单位置）与 `Module.Finite.of_submodule_quotient` 得 `L(0)` 有限。
5. **单位置链**：对系数 `c : ℕ` 归纳，用 1 的商有限性与 `L(D − P)` 的有限性拼接。
6. **任意除子**：把 `D` 截断为正部 `D⁺`，则 `L(D) ≤ L(D⁺) ≤ L(single Q c)`，
   再用 5 与子模有限性。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
set_option linter.style.haveILetI false

/-! ## 一般 Dedekind 域上的商有限性 -/

section Generic

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra F A]
  [Algebra A K] [IsFractionRing A K] [IsScalarTower F A K]

attribute [local instance] Ideal.Quotient.field

/-- **商模有限性**：若 `0 ≤ D p`，则 `L(D) / L(D − p)` 在 `F` 上有限。

这是 `codim_finrank_le_residue` 的有限性版本：不再要求 `L(D)` 与 `L(D − p)`
本身的有限维性，也不需要 `0 < D p`，只要 `0 ≤ D p`。 -/
theorem codim_quotient_finite
    (P : IsDedekindDomain.HeightOneSpectrum A) [Module.Finite F (A ⧸ P.asIdeal)]
    (p : Place F K)
    (horder : ∀ x : K, placeOrderFull F K p x = - WithZero.log (P.valuation K x))
    (π : A) (hπ : placeOrderFull F K p (algebraMap A K π) = 1)
    (D : Place F K →₀ ℤ) (hP : 0 ≤ D p) :
    Module.Finite F (↥(riemannRochSpace F K D) ⧸
        (Submodule.comap (riemannRochSpace F K D).subtype
          (riemannRochSpace F K (D - Finsupp.single p 1)))) := by
  classical
  set L := riemannRochSpace F K D with hL
  set L' := riemannRochSpace F K (D - Finsupp.single p 1) with hL'
  set n : ℕ := (D p).toNat with hn_def
  have hn : (n : ℤ) = D p := Int.toNat_of_nonneg hP
  have hπK : algebraMap A K π ≠ 0 := by
    intro h
    rw [h, placeOrderFull_zero] at hπ
    exact one_ne_zero hπ.symm
  have xOf_mem : ∀ f : ↥L, (algebraMap A K π) ^ n * (f : K) ∈ codimLocalSub (K := K) P := by
    intro f
    apply mem_codimLocalSub_of_valuation_le_one
    by_cases hf0 : (f : K) = 0
    · rw [hf0, mul_zero, map_zero]; exact zero_le_one
    · have hmem : ∀ Q, 0 ≤ D Q + placeOrderFull F K Q (f : K) :=
        (mem_riemannRochSpace_iff F K (D := D) hf0).mp f.2
      have hordp : -((n : ℤ)) ≤ placeOrderFull F K p (f : K) := by
        have hp := hmem p
        linarith
      have hx0 : (algebraMap A K π) ^ n * (f : K) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hπK) hf0
      have hxord : placeOrderFull F K p ((algebraMap A K π) ^ n * (f : K)) =
          (n : ℤ) + placeOrderFull F K p (f : K) := by
        rw [placeOrderFull_mul F K p (pow_ne_zero _ hπK) hf0,
          codimPlaceOrderFull_pow F K p hπK n, hπ, mul_one]
      have hnonneg : (0 : ℤ) ≤ placeOrderFull F K p ((algebraMap A K π) ^ n * (f : K)) := by
        rw [hxord]; linarith
      exact (codimOrder_nonneg_iff_valuation_le_one F K (P := P) (p := p) horder hx0).mp hnonneg
  let φ : ↥L →ₗ[F] (A ⧸ P.asIdeal) :=
    { toFun := fun f => codimResMap (K := K) P ⟨(algebraMap A K π) ^ n * (f : K), xOf_mem f⟩
      map_add' := by
        intro f g
        have h : (⟨(algebraMap A K π) ^ n * ((f + g : ↥L) : K),
            xOf_mem (f + g)⟩ : codimLocalSub (K := K) P) =
            ⟨(algebraMap A K π) ^ n * (f : K), xOf_mem f⟩ +
              ⟨(algebraMap A K π) ^ n * (g : K), xOf_mem g⟩ := by
          apply Subtype.ext
          simp only [Subalgebra.coe_add, Submodule.coe_add, mul_add]
        rw [h, map_add]
      map_smul' := by
        intro c f
        have h : (⟨(algebraMap A K π) ^ n * ((c • f : ↥L) : K),
            xOf_mem (c • f)⟩ : codimLocalSub (K := K) P) =
            algebraMap A (codimLocalSub (K := K) P) (algebraMap F A c) *
              ⟨(algebraMap A K π) ^ n * (f : K), xOf_mem f⟩ := by
          apply Subtype.ext
          simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Submodule.coe_smul]
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F A K]
          ring
        rw [h, map_mul, codimResMap_algebraMap, Algebra.smul_def]
        rfl }
  -- 对非零元素，`ker φ` 与 `L(D − p)` 都由同一个阈值刻画。
  have hkey : ∀ f : ↥L, (f : K) ≠ 0 →
      (φ f = 0 ↔ (1 : ℤ) - (n : ℤ) ≤ placeOrderFull F K p (f : K)) := by
    intro f hf0
    have hx0 : (algebraMap A K π) ^ n * (f : K) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hπK) hf0
    have hxord : placeOrderFull F K p ((algebraMap A K π) ^ n * (f : K)) =
        (n : ℤ) + placeOrderFull F K p (f : K) := by
      rw [placeOrderFull_mul F K p (pow_ne_zero _ hπK) hf0,
        codimPlaceOrderFull_pow F K p hπK n, hπ, mul_one]
    have hvle : P.valuation K ((algebraMap A K π) ^ n * (f : K)) ≤ 1 :=
      valuation_le_one_of_mem_codimLocalSub (P := P) (hx := xOf_mem f)
    show codimResMap (K := K) P ⟨_, xOf_mem f⟩ = 0 ↔ _
    rw [codimResMap_eq_zero_iff]
    have hne := codimOrder_eq_zero_iff F K (P := P) (p := p) horder hx0
    have hlt : P.valuation K ((algebraMap A K π) ^ n * (f : K)) < 1 ↔
        placeOrderFull F K p ((algebraMap A K π) ^ n * (f : K)) ≠ 0 := by
      rw [lt_iff_le_and_ne]
      constructor
      · intro h
        exact fun ho => h.2 (hne.mp ho)
      · intro h
        exact ⟨hvle, fun hv1 => h (hne.mpr hv1)⟩
    rw [hlt, hxord]
    constructor
    · intro h
      have hnonneg : (0 : ℤ) ≤ (n : ℤ) + placeOrderFull F K p (f : K) := by
        have := (codimOrder_nonneg_iff_valuation_le_one F K (P := P) (p := p) horder hx0).mpr hvle
        rwa [hxord] at this
      have hpos : 0 < (n : ℤ) + placeOrderFull F K p (f : K) :=
        lt_of_le_of_ne hnonneg (Ne.symm h)
      linarith
    · intro h hc
      linarith
  have hmemL' : ∀ f : ↥L, (f : K) ≠ 0 → ((f : K) ∈ L' ↔
      (1 : ℤ) - (n : ℤ) ≤ placeOrderFull F K p (f : K)) := by
    intro f hf0
    rw [mem_riemannRochSpace_iff F K (D := D - Finsupp.single p 1) hf0]
    constructor
    · intro h
      have hp := h p
      have hval : ((D - Finsupp.single p 1 : Place F K →₀ ℤ)) p = D p - 1 := by
        rw [Finsupp.sub_apply, Finsupp.single_eq_same]
      rw [hval] at hp
      linarith
    · intro h Q
      by_cases hQ : Q = p
      · rw [hQ]
        have hval : ((D - Finsupp.single p 1 : Place F K →₀ ℤ)) p = D p - 1 := by
          rw [Finsupp.sub_apply, Finsupp.single_eq_same]
        rw [hval]
        linarith
      · have hval : ((D - Finsupp.single p 1 : Place F K →₀ ℤ)) Q = D Q := by
          rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hQ, sub_zero]
        rw [hval]
        exact (mem_riemannRochSpace_iff F K (D := D) hf0).mp f.2 Q
  have hker : Submodule.comap L.subtype L' = LinearMap.ker φ := by
    ext f
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    by_cases hf0 : (f : K) = 0
    · have hf : f = 0 := Subtype.ext hf0
      subst hf
      simp
    · exact (hmemL' f hf0).trans (hkey f hf0).symm
  rw [hker]
  -- `range φ ≤ ⊤`，而 `A ⧸ P` 在 `F` 上有限，故 `range φ` 有限。
  haveI : Module.Finite F (⊤ : Submodule F (A ⧸ P.asIdeal)) := inferInstance
  haveI hrange : Module.Finite F (LinearMap.range φ) :=
    Submodule.finiteDimensional_of_le (le_top : LinearMap.range φ ≤ ⊤)
  exact Module.Finite.equiv (LinearMap.quotKerEquivRange φ).symm

end Generic

/-! ## 有限图表 -/

section Finite

/-- 有限图表上单位置商的有限性。 -/
theorem riemannRochSpace_quotient_finite_inl
    (D : Place F K →₀ ℤ) (P : FinitePlace F K) (hP : 0 ≤ D (Sum.inl P)) :
    Module.Finite F (↥(riemannRochSpace F K D) ⧸
        (Submodule.comap (riemannRochSpace F K D).subtype
          (riemannRochSpace F K (D - Finsupp.single (Sum.inl P) 1)))) := by
  haveI hFFXK : IsScalarTower F F[X] K := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [IsScalarTower.algebraMap_apply F F⟮X⟯ K c,
        IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K (algebraMap F F[X] c),
        IsScalarTower.algebraMap_apply F F[X] F⟮X⟯ c]
  haveI hFBK : IsScalarTower F (ringOfIntegers F K) K := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [show algebraMap F (ringOfIntegers F K) c =
        algebraMap F[X] (ringOfIntegers F K) (algebraMap F F[X] c) from rfl,
      ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K (algebraMap F F[X] c),
      ← IsScalarTower.algebraMap_apply F F[X] K c]
  obtain ⟨π, hπ⟩ := exists_uniformizer F K P
  have hπ' : placeOrderFull F K (Sum.inl P) (algebraMap (ringOfIntegers F K) K π) = 1 := by
    rw [placeOrderFull_inl]
    exact hπ
  have horder : ∀ x : K, placeOrderFull F K (Sum.inl P) x =
      - WithZero.log ((P.valuation K) x) := fun x => rfl
  haveI : Module.Finite F (ringOfIntegers F K ⧸ P.asIdeal) := residueFinite_inl F K P
  exact codim_quotient_finite (F := F) (K := K) (A := ringOfIntegers F K)
    P (Sum.inl P) horder π hπ' D hP

end Finite

/-! ## 无穷远图表 -/

section Infinity

/-- 无穷远图表上单位置商的有限性。 -/
theorem riemannRochSpace_quotient_finite_inr
    (D : Place F K →₀ ℤ) (Q : InfinityPlace F K) (hQ : 0 ≤ D (Sum.inr Q)) :
    Module.Finite F (↥(riemannRochSpace F K D) ⧸
        (Submodule.comap (riemannRochSpace F K D).subtype
          (riemannRochSpace F K (D - Finsupp.single (Sum.inr Q) 1)))) := by
  haveI hFAK : IsScalarTower F ↥(infinityPolynomials F K) K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI hFBK : IsScalarTower F (InfinityIntegers F K) K := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [show algebraMap F (InfinityIntegers F K) c =
        algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
          (algebraMap F ↥(infinityPolynomials F K) c) from rfl,
      ← IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K) (InfinityIntegers F K) K
        (algebraMap F ↥(infinityPolynomials F K) c),
      ← IsScalarTower.algebraMap_apply F ↥(infinityPolynomials F K) K c]
  obtain ⟨π, hπ⟩ := exists_uniformizer_infinity F K Q
  have hπ' : placeOrderFull F K (Sum.inr Q) (algebraMap (InfinityIntegers F K) K π) = 1 := by
    rw [placeOrderFull_inr]
    exact hπ
  have horder : ∀ x : K, placeOrderFull F K (Sum.inr Q) x =
      - WithZero.log ((Q.valuation K) x) := fun x => rfl
  haveI : Module.Finite F (InfinityIntegers F K ⧸ Q.asIdeal) := residueFinite_inr F K Q
  exact codim_quotient_finite (F := F) (K := K) (A := InfinityIntegers F K)
    Q (Sum.inr Q) horder π hπ' D hQ

end Infinity

/-! ## 有限位置的存在性与次数正性 -/

omit [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K] [Algebra F K]
  [IsScalarTower F F⟮X⟯ K] in
/-- 函数域总存在有限位置（非零素理想）。 -/
theorem finitePlace_nonempty : Nonempty (FinitePlace F K) := by
  obtain ⟨p, hne, hmax⟩ :=
    Ring.exists_maximal_of_not_isField (FunctionField.ringOfIntegers.not_isField F K)
  exact ⟨⟨p, hmax.isPrime, hne⟩⟩

/-- 有限位置的剩余次数为正。 -/
theorem placeDegree_pos (P : FinitePlace F K) : 0 < placeDegree F K P := by
  haveI : Module.Finite F (ringOfIntegers F K ⧸ P.asIdeal) := residueFinite_inl F K P
  haveI : Nontrivial (ringOfIntegers F K ⧸ P.asIdeal) :=
    Ideal.Quotient.nontrivial_iff.mpr (inferInstance : P.asIdeal.IsMaximal).ne_top
  exact Module.finrank_pos

/-! ## `L(0)` 的有限维性 -/

/-- `L(0)` 在 `F` 上有限维。 -/
theorem finiteDimensional_riemannRochSpace_zero :
    FiniteDimensional F ↥(riemannRochSpace F K 0) := by
  obtain ⟨P₀⟩ := finitePlace_nonempty F K
  have hdeg : trueDegreeOf F K (Finsupp.single (Sum.inl P₀) (-1 : ℤ)) =
      - (placeDegree F K P₀ : ℤ) := by
    rw [trueDegreeOf_single, truePlaceDegree_inl]
    ring
  have hbot : riemannRochSpace F K (Finsupp.single (Sum.inl P₀) (-1 : ℤ)) = ⊥ := by
    apply riemannRochSpace_eq_bot_of_trueDegreeOf_neg
    rw [hdeg]
    have := placeDegree_pos F K P₀
    omega
  have hsub : (0 : Place F K →₀ ℤ) - Finsupp.single (Sum.inl P₀) (1 : ℤ) =
      Finsupp.single (Sum.inl P₀) (-1 : ℤ) := by
    rw [zero_sub]
    ext R
    by_cases hR : R = Sum.inl P₀
    · subst hR
      simp
    · simp only [Finsupp.neg_apply, Finsupp.single_eq_of_ne hR, neg_zero]
  have hcomap_bot : Submodule.comap (riemannRochSpace F K 0).subtype
      (⊥ : Submodule F K) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [Submodule.mem_comap] at hf
    exact Subtype.ext (by simpa using hf)
  haveI : Module.Finite F ↥(Submodule.comap (riemannRochSpace F K 0).subtype
      (riemannRochSpace F K (0 - Finsupp.single (Sum.inl P₀) 1))) := by
    rw [hsub, hbot, hcomap_bot]
    infer_instance
  haveI hquot : Module.Finite F (↥(riemannRochSpace F K 0) ⧸
      (Submodule.comap (riemannRochSpace F K 0).subtype
        (riemannRochSpace F K (0 - Finsupp.single (Sum.inl P₀) 1)))) :=
    riemannRochSpace_quotient_finite_inl F K 0 P₀ le_rfl
  exact Module.Finite.of_submodule_quotient
    (Submodule.comap (riemannRochSpace F K 0).subtype
      (riemannRochSpace F K (0 - Finsupp.single (Sum.inl P₀) 1)))

/-! ## 单位置链 -/

/-- 单个有限位置的正系数除子对应的空间有限维。 -/
theorem finiteDimensional_riemannRochSpace_single_inl
    (P : FinitePlace F K) (c : ℕ) :
    FiniteDimensional F ↥(riemannRochSpace F K (Finsupp.single (Sum.inl P) (c : ℤ))) := by
  induction c with
  | zero =>
    have h0 : ((0 : ℕ) : ℤ) = 0 := by norm_num
    rw [h0, Finsupp.single_zero]
    exact finiteDimensional_riemannRochSpace_zero F K
  | succ c ih =>
    set D : Place F K →₀ ℤ := Finsupp.single (Sum.inl P) (((c + 1 : ℕ) : ℤ)) with hD
    have hDsub : D - Finsupp.single (Sum.inl P) 1 =
        Finsupp.single (Sum.inl P) ((c : ℕ) : ℤ) := by
      ext R
      by_cases hR : R = Sum.inl P
      · subst hR
        simp only [Finsupp.sub_apply, hD, Finsupp.single_eq_same]
        push_cast
        ring
      · simp only [Finsupp.sub_apply, hD, Finsupp.single_eq_of_ne hR, sub_zero]
    have hle : riemannRochSpace F K (D - Finsupp.single (Sum.inl P) 1) ≤
        riemannRochSpace F K D := by
      refine riemannRochSpace_mono F K (fun R => ?_)
      rw [Finsupp.sub_apply]
      have hsingle : (0 : ℤ) ≤ Finsupp.single (Sum.inl P) (1 : ℤ) R := by
        by_cases hR : R = Sum.inl P
        · rw [← hR, Finsupp.single_eq_same]
          norm_num
        · rw [Finsupp.single_eq_of_ne hR]
      linarith
    haveI hfinL' : Module.Finite F
        ↥(riemannRochSpace F K (D - Finsupp.single (Sum.inl P) 1)) := by
      rw [hDsub]
      exact ih
    haveI hfinComap : Module.Finite F ↥(Submodule.comap (riemannRochSpace F K D).subtype
        (riemannRochSpace F K (D - Finsupp.single (Sum.inl P) 1))) :=
      Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hle).symm
    haveI hquot : Module.Finite F (↥(riemannRochSpace F K D) ⧸
        (Submodule.comap (riemannRochSpace F K D).subtype
          (riemannRochSpace F K (D - Finsupp.single (Sum.inl P) 1)))) :=
      riemannRochSpace_quotient_finite_inl F K D P (by
        rw [hD, Finsupp.single_eq_same]
        positivity)
    exact Module.Finite.of_submodule_quotient
      (Submodule.comap (riemannRochSpace F K D).subtype
        (riemannRochSpace F K (D - Finsupp.single (Sum.inl P) 1)))

/-- 单个无穷远位置的正系数除子对应的空间有限维。 -/
theorem finiteDimensional_riemannRochSpace_single_inr
    (Q : InfinityPlace F K) (c : ℕ) :
    FiniteDimensional F ↥(riemannRochSpace F K (Finsupp.single (Sum.inr Q) (c : ℤ))) := by
  induction c with
  | zero =>
    have h0 : ((0 : ℕ) : ℤ) = 0 := by norm_num
    rw [h0, Finsupp.single_zero]
    exact finiteDimensional_riemannRochSpace_zero F K
  | succ c ih =>
    set D : Place F K →₀ ℤ := Finsupp.single (Sum.inr Q) (((c + 1 : ℕ) : ℤ)) with hD
    have hDsub : D - Finsupp.single (Sum.inr Q) 1 =
        Finsupp.single (Sum.inr Q) ((c : ℕ) : ℤ) := by
      ext R
      by_cases hR : R = Sum.inr Q
      · subst hR
        simp only [Finsupp.sub_apply, hD, Finsupp.single_eq_same]
        push_cast
        ring
      · simp only [Finsupp.sub_apply, hD, Finsupp.single_eq_of_ne hR, sub_zero]
    have hle : riemannRochSpace F K (D - Finsupp.single (Sum.inr Q) 1) ≤
        riemannRochSpace F K D := by
      refine riemannRochSpace_mono F K (fun R => ?_)
      rw [Finsupp.sub_apply]
      have hsingle : (0 : ℤ) ≤ Finsupp.single (Sum.inr Q) (1 : ℤ) R := by
        by_cases hR : R = Sum.inr Q
        · rw [← hR, Finsupp.single_eq_same]
          norm_num
        · rw [Finsupp.single_eq_of_ne hR]
      linarith
    haveI hfinL' : Module.Finite F
        ↥(riemannRochSpace F K (D - Finsupp.single (Sum.inr Q) 1)) := by
      rw [hDsub]
      exact ih
    haveI hfinComap : Module.Finite F ↥(Submodule.comap (riemannRochSpace F K D).subtype
        (riemannRochSpace F K (D - Finsupp.single (Sum.inr Q) 1))) :=
      Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hle).symm
    haveI hquot : Module.Finite F (↥(riemannRochSpace F K D) ⧸
        (Submodule.comap (riemannRochSpace F K D).subtype
          (riemannRochSpace F K (D - Finsupp.single (Sum.inr Q) 1)))) :=
      riemannRochSpace_quotient_finite_inr F K D Q (by
        rw [hD, Finsupp.single_eq_same]
        positivity)
    exact Module.Finite.of_submodule_quotient
      (Submodule.comap (riemannRochSpace F K D).subtype
        (riemannRochSpace F K (D - Finsupp.single (Sum.inr Q) 1)))

/-! ## 任意除子 -/

/-- **任意除子的 Riemann–Roch 空间有限维**。 -/
theorem finiteDimensional_riemannRochSpace (D : Place F K →₀ ℤ) :
    FiniteDimensional F ↥(riemannRochSpace F K D) := by
  classical
  set Dpos : Place F K →₀ ℤ :=
    Finsupp.mapRange (fun z : ℤ => max z 0) (by simp) D with hDpos
  have hle : ∀ P, D P ≤ Dpos P := by
    intro P
    rw [hDpos, Finsupp.mapRange_apply]
    exact le_max_left _ _
  have hnonneg : ∀ P, 0 ≤ Dpos P := by
    intro P
    rw [hDpos, Finsupp.mapRange_apply]
    exact le_max_right _ _
  -- 对非负除子按系数总和做强归纳；每步在某个正系数位置减一。
  have key : ∀ n : ℕ, ∀ E : Place F K →₀ ℤ, (∀ P, 0 ≤ E P) →
      (E.sum (fun _ c => c)).toNat = n →
      FiniteDimensional F ↥(riemannRochSpace F K E) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro E hE hN
      by_cases hE0 : E = 0
      · subst hE0
        exact finiteDimensional_riemannRochSpace_zero F K
      · have hex : ∃ P, 0 < E P := by
          by_contra h
          apply hE0
          ext Q
          exact le_antisymm (not_lt.mp (not_exists.mp h Q)) (hE Q)
        obtain ⟨P, hP⟩ := hex
        have hE' : ∀ Q, 0 ≤ (E - Finsupp.single P 1 : Place F K →₀ ℤ) Q := by
          intro Q
          rw [Finsupp.sub_apply]
          by_cases hQ : Q = P
          · subst hQ
            rw [Finsupp.single_eq_same]
            linarith
          · rw [Finsupp.single_eq_of_ne hQ, sub_zero]
            exact hE Q
        have hSadd : E.sum (fun _ c => c) =
            (E - Finsupp.single P 1).sum (fun _ c => c) +
              (Finsupp.single P (1 : ℤ)).sum (fun _ c => c) := by
          conv_lhs => rw [← sub_add_cancel E (Finsupp.single P 1)]
          rw [Finsupp.sum_add_index']
          · intro Q; simp
          · intro Q a b; ring
        have hSingle : (Finsupp.single P (1 : ℤ)).sum (fun _ c => c) = 1 := by
          rw [Finsupp.sum_single_index (by simp)]
        have hSnonneg : 0 ≤ (E - Finsupp.single P 1).sum (fun _ c => c) := by
          refine Finsupp.sum_nonneg ?_
          intro Q _
          exact hE' Q
        have hN' : ((E - Finsupp.single P 1).sum (fun _ c => c)).toNat < n := by
          rw [← hN, hSadd, hSingle, Int.toNat_add hSnonneg (by norm_num : (0 : ℤ) ≤ 1)]
          omega
        have hE'fin : FiniteDimensional F
            ↥(riemannRochSpace F K (E - Finsupp.single P 1)) :=
          ih _ hN' (E - Finsupp.single P 1) hE' rfl
        have hle_mono : riemannRochSpace F K (E - Finsupp.single P 1) ≤
            riemannRochSpace F K E := by
          refine riemannRochSpace_mono F K (fun Q => ?_)
          rw [Finsupp.sub_apply]
          have hsingle : (0 : ℤ) ≤ Finsupp.single P (1 : ℤ) Q := by
            by_cases hQ : Q = P
            · rw [← hQ, Finsupp.single_eq_same]; norm_num
            · rw [Finsupp.single_eq_of_ne hQ]
          linarith
        haveI hfinL' : Module.Finite F
            ↥(riemannRochSpace F K (E - Finsupp.single P 1)) := hE'fin
        haveI hfinComap : Module.Finite F
            ↥(Submodule.comap (riemannRochSpace F K E).subtype
              (riemannRochSpace F K (E - Finsupp.single P 1))) :=
          Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hle_mono).symm
        haveI hquot : Module.Finite F (↥(riemannRochSpace F K E) ⧸
            (Submodule.comap (riemannRochSpace F K E).subtype
              (riemannRochSpace F K (E - Finsupp.single P 1)))) := by
          rcases P with Pf | Pi
          · exact riemannRochSpace_quotient_finite_inl F K E Pf (le_of_lt hP)
          · exact riemannRochSpace_quotient_finite_inr F K E Pi (le_of_lt hP)
        exact Module.Finite.of_submodule_quotient
          (Submodule.comap (riemannRochSpace F K E).subtype
            (riemannRochSpace F K (E - Finsupp.single P 1)))
  have hDposFin : FiniteDimensional F ↥(riemannRochSpace F K Dpos) :=
    key (Dpos.sum (fun _ c => c)).toNat Dpos hnonneg rfl
  haveI := hDposFin
  exact Submodule.finiteDimensional_of_le (riemannRochSpace_mono F K hle)

end

end FormalDerivative
