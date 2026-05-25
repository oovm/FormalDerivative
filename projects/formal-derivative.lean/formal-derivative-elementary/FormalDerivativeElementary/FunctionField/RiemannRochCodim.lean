import FormalDerivativeElementary.FunctionField.TrueDegree
import FormalDerivative.Algebra.FunctionFieldDerivativeOrder
import FormalDerivative.Algebra.FunctionFieldInfinityChart
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Riemann–Roch 的 `codim ≤ 1` 步：剩余域首项映射

设 `K / F` 是函数域，`D` 是完整位置集 `Place F K` 上的除子，`P` 是一个位置且
`0 < D P`。本文件证明

`dim_F (L(D) / L(D − P)) ≤ deg(P)`，

即 `L(D)` 模去 `L(D − P)` 的维数不超过 `P` 的剩余次数。

证明路线：

1. 取位置 `P` 的一致化因子 `π`，把 `f ∈ L(D)` 映为
   `π ^ (D P) · f`，由 `D P + ord_P f ≥ 0` 知它落在 `P` 的局部整数环中；
2. 通过局部化 `O_P ≅ A[1/P]` 的剩余映射 `O_P → A ⧸ P` 得到 `F`-线性映射
   `φ : L(D) → A ⧸ P`；
3. 证明 `ker φ = L(D − P)`（残类为零当且仅当阶严格大于 `−D P`）；
4. 由第一同构定理得到维数不等式，右侧 `finrank F (A ⧸ P)` 恰为位置剩余次数。

本文件把局部化 / 剩余映射的构造对一般 Dedekind 域 `A`（`K` 的整数环）写成通用引理，
再分别用于有限图表 `ringOfIntegers` 与无穷远图表 `InfinityIntegers`。

## 说明

`placeDegree` / `infinityDegree` 按定义就是 `Module.finrank F (A ⧸ P.asIdeal)`，
但该商模在 `F` 上的有限性（剩余域是常数域的有限扩张）在本项目中尚未有现成实例。
因此通用引理与最终定理把 `Module.Finite F (A ⧸ P.asIdeal)` 作为显式假设；
除此之外的假设与目标陈述与要求一致。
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

/-! ## 一般 Dedekind 域上的局部化与剩余映射 -/

section Generic

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra F A]
  [Algebra A K] [IsFractionRing A K] [IsScalarTower F A K]

attribute [local instance] Ideal.Quotient.field

/-- 高度一素理想 `P` 处的局部化，视为 `K` 的 `A`-子代数。 -/
abbrev codimLocalSub (P : IsDedekindDomain.HeightOneSpectrum A) : Subalgebra A K :=
  Localization.subalgebra.ofField K P.asIdeal.primeCompl
    (P.asIdeal.primeCompl_le_nonZeroDivisors)

/-- 不在 `P` 中的元素在 `A ⧸ P` 中的像可逆。 -/
lemma codimResUnit (P : IsDedekindDomain.HeightOneSpectrum A) (y : P.asIdeal.primeCompl) :
    IsUnit (Ideal.Quotient.mk P.asIdeal (y : A)) := by
  refine isUnit_iff_ne_zero.mpr ?_
  rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact y.2

/-- 局部化到 `A ⧸ P` 的剩余映射。 -/
noncomputable def codimResMap (P : IsDedekindDomain.HeightOneSpectrum A) :
    codimLocalSub (K := K) P →+* (A ⧸ P.asIdeal) :=
  IsLocalization.lift (M := P.asIdeal.primeCompl) (S := codimLocalSub (K := K) P)
    (g := Ideal.Quotient.mk P.asIdeal) (codimResUnit P)

@[simp] lemma codimResMap_algebraMap (P : IsDedekindDomain.HeightOneSpectrum A) (a : A) :
    codimResMap (K := K) P (algebraMap A (codimLocalSub (K := K) P) a) =
      Ideal.Quotient.mk P.asIdeal a :=
  IsLocalization.lift_eq (M := P.asIdeal.primeCompl) (S := codimLocalSub (K := K) P) _ _

lemma codimCoe_algebraMap (P : IsDedekindDomain.HeightOneSpectrum A) (a : A) :
    ((algebraMap A (codimLocalSub (K := K) P) a : codimLocalSub (K := K) P) : K) =
      algebraMap A K a :=
  rfl

/-- 剩余映射取零当且仅当赋值小于一。 -/
lemma codimResMap_eq_zero_iff (P : IsDedekindDomain.HeightOneSpectrum A)
    (x : codimLocalSub (K := K) P) :
    codimResMap (K := K) P x = 0 ↔ P.valuation K (x : K) < 1 := by
  obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj (M := P.asIdeal.primeCompl)
    (S := codimLocalSub (K := K) P) x
  have hψ : codimResMap (K := K) P x * Ideal.Quotient.mk P.asIdeal (s : A) =
      Ideal.Quotient.mk P.asIdeal a := by
    have h := congrArg (codimResMap (K := K) P) hxs
    simpa only [map_mul, codimResMap_algebraMap] using h
  have hsne : Ideal.Quotient.mk P.asIdeal (s : A) ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact s.2
  have hzero : codimResMap (K := K) P x = 0 ↔ Ideal.Quotient.mk P.asIdeal a = 0 := by
    constructor
    · intro h
      rw [h, zero_mul] at hψ
      exact hψ.symm
    · intro h
      rw [h] at hψ
      rcases mul_eq_zero.mp hψ with h' | h'
      · exact h'
      · exact absurd h' hsne
  rw [hzero, Ideal.Quotient.eq_zero_iff_mem]
  have hK : (x : K) * algebraMap A K (s : A) = algebraMap A K a := by
    have h := congrArg (fun z : codimLocalSub (K := K) P => (z : K)) hxs
    simpa only [Subalgebra.coe_mul, codimCoe_algebraMap] using h
  have hs1 : P.valuation K (algebraMap A K (s : A)) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact s.2
  have hva : P.valuation K (algebraMap A K a) = P.valuation K (x : K) := by
    rw [← hK, map_mul, hs1, mul_one]
  rw [← hva, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]

/-- 赋值不超过一的元素属于局部化。 -/
lemma mem_codimLocalSub_of_valuation_le_one (P : IsDedekindDomain.HeightOneSpectrum A)
    {x : K} (hx : P.valuation K x ≤ 1) : x ∈ codimLocalSub (K := K) P := by
  obtain ⟨n, d, hnd⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer P x hx
  refine ⟨n, d, d.2, ?_⟩
  have hd0 : (d : A) ≠ 0 := fun h => d.2 (h ▸ P.asIdeal.zero_mem)
  have hdK : algebraMap A K (d : A) ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hd0
  rw [eq_mul_inv_iff_mul_eq₀ hdK]
  exact hnd

/-- 局部化中的元素赋值不超过一。 -/
lemma valuation_le_one_of_mem_codimLocalSub (P : IsDedekindDomain.HeightOneSpectrum A)
    {x : K} (hx : x ∈ codimLocalSub (K := K) P) : P.valuation K x ≤ 1 := by
  obtain ⟨a, s, hs, rfl⟩ := hx
  rw [map_mul, map_inv₀]
  have hs1 : P.valuation K (algebraMap A K (s : A)) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact hs
  rw [hs1, inv_one, mul_one]
  exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one P a

/-- 完整位置阶的幂公式。 -/
theorem codimPlaceOrderFull_pow (p : Place F K) {x : K} (hx : x ≠ 0) (m : ℕ) :
    placeOrderFull F K p (x ^ m) = (m : ℤ) * placeOrderFull F K p x := by
  induction m with
  | zero => rw [pow_zero]; simp [placeOrderFull_one]
  | succ m ih =>
    rw [pow_succ, placeOrderFull_mul F K p (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

/-- 阶非负等价于赋值不超过一。 -/
theorem codimOrder_nonneg_iff_valuation_le_one {P : IsDedekindDomain.HeightOneSpectrum A}
    {p : Place F K} (horder : ∀ x : K, placeOrderFull F K p x = - WithZero.log (P.valuation K x))
    {x : K} (hx : x ≠ 0) :
    (0 : ℤ) ≤ placeOrderFull F K p x ↔ P.valuation K x ≤ 1 := by
  have hv : P.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hexp : P.valuation K x = WithZero.exp (-(placeOrderFull F K p x)) := by
    rw [horder x, neg_neg, WithZero.exp_log hv]
  constructor
  · intro h
    rw [hexp, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (neg_nonpos.mpr h)
  · intro h
    rw [hexp, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
    exact neg_nonpos.mp h

/-- 阶为零等价于赋值等于一。 -/
theorem codimOrder_eq_zero_iff {P : IsDedekindDomain.HeightOneSpectrum A}
    {p : Place F K} (horder : ∀ x : K, placeOrderFull F K p x = - WithZero.log (P.valuation K x))
    {x : K} (hx : x ≠ 0) :
    placeOrderFull F K p x = 0 ↔ P.valuation K x = 1 := by
  have hv : P.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  constructor
  · intro h
    have h' : -WithZero.log (P.valuation K x) = 0 := by rw [← horder x]; exact h
    have hlog : WithZero.log (P.valuation K x) = 0 := neg_eq_zero.mp h'
    calc P.valuation K x = WithZero.exp (WithZero.log (P.valuation K x)) :=
          (WithZero.exp_log hv).symm
      _ = WithZero.exp 0 := by rw [hlog]
      _ = 1 := by simp
  · intro h
    rw [horder x, h]
    simp

/-- **主引理**：`L(D) / L(D − P)` 的 `F`-维数不超过 `A ⧸ P` 的 `F`-维数。 -/
theorem codim_finrank_le_residue
    (P : IsDedekindDomain.HeightOneSpectrum A) [Module.Finite F (A ⧸ P.asIdeal)]
    (p : Place F K)
    (horder : ∀ x : K, placeOrderFull F K p x = - WithZero.log (P.valuation K x))
    (π : A) (hπ : placeOrderFull F K p (algebraMap A K π) = 1)
    (D : Place F K →₀ ℤ) (hP : 0 < D p)
    [FiniteDimensional F ↥(riemannRochSpace F K D)]
    [FiniteDimensional F ↥(riemannRochSpace F K (D - Finsupp.single p 1))] :
    Module.finrank F (↥(riemannRochSpace F K D) ⧸
        (Submodule.comap (riemannRochSpace F K D).subtype
          (riemannRochSpace F K (D - Finsupp.single p 1)))) ≤
      Module.finrank F (A ⧸ P.asIdeal) := by
  classical
  set L := riemannRochSpace F K D with hL
  set L' := riemannRochSpace F K (D - Finsupp.single p 1) with hL'
  set n : ℕ := (D p).toNat with hn_def
  have hn : (n : ℤ) = D p := Int.toNat_of_nonneg (le_of_lt hP)
  have hn1 : (1 : ℤ) ≤ (n : ℤ) := by rw [hn]; exact hP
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
  have hkey : ∀ f : ↥L, φ f = 0 ↔ (1 : ℤ) - (n : ℤ) ≤ placeOrderFull F K p (f : K) := by
    intro f
    by_cases hf0 : (f : K) = 0
    · have hval0 : (algebraMap A K π) ^ n * (f : K) = 0 := by rw [hf0, mul_zero]
      have hz : (⟨(algebraMap A K π) ^ n * (f : K), xOf_mem f⟩ :
          codimLocalSub (K := K) P) = 0 :=
        Subtype.ext hval0
      have hφ0 : φ f = 0 := by
        show codimResMap (K := K) P ⟨(algebraMap A K π) ^ n * (f : K), xOf_mem f⟩ = 0
        exact (congrArg (codimResMap (K := K) P) hz).trans (map_zero _)
      rw [hφ0]
      constructor
      · intro _
        rw [hf0, placeOrderFull_zero]
        linarith
      · intro _; rfl
    · have hx0 : (algebraMap A K π) ^ n * (f : K) ≠ 0 :=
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
  have hmemL' : ∀ f : ↥L, (f : K) ∈ L' ↔
      (1 : ℤ) - (n : ℤ) ≤ placeOrderFull F K p (f : K) := by
    intro f
    by_cases hf0 : (f : K) = 0
    · constructor
      · intro _
        rw [hf0, placeOrderFull_zero]
        linarith
      · intro _
        rw [hf0]
        exact L'.zero_mem
    · rw [mem_riemannRochSpace_iff F K (D := D - Finsupp.single p 1) hf0]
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
    exact (hmemL' f).trans (hkey f).symm
  rw [hker]
  calc Module.finrank F (↥L ⧸ LinearMap.ker φ)
      = Module.finrank F (LinearMap.range φ) := (LinearMap.quotKerEquivRange φ).finrank_eq
    _ ≤ Module.finrank F (A ⧸ P.asIdeal) := Submodule.finrank_le _

end Generic

/-! ## 有限图表 -/

section Finite

/-- 有限图表上的维数不等式。 -/
theorem finrank_quotient_le_placeDegree_inl
    (D : Place F K →₀ ℤ) (P : FinitePlace F K) (hP : 0 < D (Sum.inl P))
    [FiniteDimensional F ↥(riemannRochSpace F K D)]
    [FiniteDimensional F ↥(riemannRochSpace F K (D - Finsupp.single (Sum.inl P) 1))]
    [Module.Finite F (ringOfIntegers F K ⧸ P.asIdeal)] :
    Module.finrank F (↥(riemannRochSpace F K D) ⧸
        (Submodule.comap (riemannRochSpace F K D).subtype
          (riemannRochSpace F K (D - Finsupp.single (Sum.inl P) 1)))) ≤
      placeDegreeFull F K (Sum.inl P) := by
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
  have hmain := codim_finrank_le_residue (F := F) (K := K) (A := ringOfIntegers F K)
    P (Sum.inl P) horder π hπ' D hP
  simpa only [placeDegreeFull_inl, placeDegree] using hmain

end Finite

/-! ## 无穷远图表 -/

section Infinity

/-- 无穷远图表上的维数不等式。 -/
theorem finrank_quotient_le_placeDegree_inr
    (D : Place F K →₀ ℤ) (P : InfinityPlace F K) (hP : 0 < D (Sum.inr P))
    [FiniteDimensional F ↥(riemannRochSpace F K D)]
    [FiniteDimensional F ↥(riemannRochSpace F K (D - Finsupp.single (Sum.inr P) 1))]
    [Module.Finite F (InfinityIntegers F K ⧸ P.asIdeal)] :
    Module.finrank F (↥(riemannRochSpace F K D) ⧸
        (Submodule.comap (riemannRochSpace F K D).subtype
          (riemannRochSpace F K (D - Finsupp.single (Sum.inr P) 1)))) ≤
      placeDegreeFull F K (Sum.inr P) := by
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
  obtain ⟨π, hπ⟩ := exists_uniformizer_infinity F K P
  have hπ' : placeOrderFull F K (Sum.inr P) (algebraMap (InfinityIntegers F K) K π) = 1 := by
    rw [placeOrderFull_inr]
    exact hπ
  have horder : ∀ x : K, placeOrderFull F K (Sum.inr P) x =
      - WithZero.log ((P.valuation K) x) := fun x => rfl
  have hmain := codim_finrank_le_residue (F := F) (K := K) (A := InfinityIntegers F K)
    P (Sum.inr P) horder π hπ' D hP
  simpa only [placeDegreeFull_inr, infinityDegree] using hmain

end Infinity

/-! ## 合并位置集上的主定理 -/

/-- **Riemann–Roch 的 `codim` 步**。

`L(D) / L(D − P)` 在 `F` 上的维数不超过 `P` 的剩余次数 `placeDegreeFull P`。

额外假设 `hfinl` / `hfinr` 断言各位置的剩余域（即相应的 `A ⧸ P`）在 `F` 上有限；
本项目尚未提供该有限性的现成实例，故此处显式给出。 -/
theorem riemannRochSpace_quotient_finrank_le
    (D : Place F K →₀ ℤ) (P : Place F K) (hP : 0 < D P)
    [FiniteDimensional F ↥(riemannRochSpace F K D)]
    [FiniteDimensional F ↥(riemannRochSpace F K (D - Finsupp.single P 1))]
    (hfinl : ∀ Q : FinitePlace F K, Module.Finite F (ringOfIntegers F K ⧸ Q.asIdeal))
    (hfinr : ∀ Q : InfinityPlace F K, Module.Finite F (InfinityIntegers F K ⧸ Q.asIdeal)) :
    Module.finrank F (↥(riemannRochSpace F K D) ⧸
        (Submodule.comap (riemannRochSpace F K D).subtype
          (riemannRochSpace F K (D - Finsupp.single P 1)))) ≤
      placeDegreeFull F K P := by
  rcases P with Q | Q
  · letI : Module.Finite F (ringOfIntegers F K ⧸ Q.asIdeal) := hfinl Q
    exact finrank_quotient_le_placeDegree_inl F K D Q hP
  · letI : Module.Finite F (InfinityIntegers F K ⧸ Q.asIdeal) := hfinr Q
    exact finrank_quotient_le_placeDegree_inr F K D Q hP

end

end FormalDerivative
