import Mathlib.GroupTheory.QuotientGroup.Basic

import FormalDerivative.Algebra.Differentiation
import FormalDerivative.Foundation.LogMap

/-!
# Ax 配对：可实现乘法类上的模常数加法

给定交换环 `K` 上的导子 `D`（Ax 语境取特征零域），本文件构造 Ax–Schanuel 定理所需的“按题原初加法”：

* 常数加法子群 `constantSubgroup D hD = ker D`；
* 单位对数导数 `unitLogDeriv D u = D u / u`，把 `Kˣ` 的乘法送到 `K` 的加法；
* 可实现单位子群 `realizableUnits D hD`，由那些对数导数恰好是某个 `D x` 的单位组成；
* 配对类 `pairingClass`，把 `u` 送到原函数 `x` 在 `K ⧸ C` 中的类；
* `λ` 的乘法加性、核为常数单位，以及有限乘积的整数幂判据。

这里不假设 `D` 有全局原函数，也不构造指数或对数函数；只在真正可实现的乘法类上
读取环境域已有的加法。特征零并非本文件每条代数恒等式的前提，但它是 Ax 下界
额外一项 `+1` 的适用语境。
-/

namespace FormalDerivativeSchanuel

open FormalDerivative

variable {K : Type*} [CommRing K]

/-! ## 常数子群与单位对数导数 -/

/-- 导子的核，作为加法子群；在特征零情形这就是常数域。 -/
def constantSubgroup (D : K → K) (hD : IsDerivation D) : AddSubgroup K where
  carrier := {c | D c = 0}
  zero_mem' := hD.map_zero
  add_mem' := by
    intro a b ha hb
    have ha' : D a = 0 := ha
    have hb' : D b = 0 := hb
    change D (a + b) = 0
    rw [hD.map_add, ha', hb', add_zero]
  neg_mem' := by
    intro a ha
    have ha' : D a = 0 := ha
    change D (-a) = 0
    rw [hD.map_neg, ha', neg_zero]

/-- 常数子群的元素正是导数为零的元素。 -/
@[simp]
theorem mem_constantSubgroup {D : K → K} {hD : IsDerivation D} {c : K} :
    c ∈ constantSubgroup D hD ↔ D c = 0 :=
  Iff.rfl

/-- 单位上的对数导数 `D u / u`，复用核心包的定义。 -/
noncomputable def unitLogDeriv (D : K → K) (u : Kˣ) : K :=
  derivationLog D u

/-- 单位对数导数把单位元送到零。 -/
theorem unitLogDeriv_one {D : K → K} (hD : IsDerivation D) :
    unitLogDeriv D 1 = 0 := by
  unfold unitLogDeriv derivationLog
  simp [hD.map_one]

/-- 单位对数导数的乘法加性。 -/
theorem unitLogDeriv_mul {D : K → K} (hD : IsDerivation D) (u v : Kˣ) :
    unitLogDeriv D (u * v) = unitLogDeriv D u + unitLogDeriv D v :=
  derivationLog_mul hD u v

/-- 逆单位取负的对数导数。 -/
theorem unitLogDeriv_inv {D : K → K} (hD : IsDerivation D) (u : Kˣ) :
    unitLogDeriv D u⁻¹ = -unitLogDeriv D u := by
  have h := unitLogDeriv_mul hD u u⁻¹
  rw [mul_inv_cancel, unitLogDeriv_one hD] at h
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h.symm)

/-- 单位对数导数作为广义对数形式映射 `Kˣ → K`。 -/
noncomputable def unitLogMap (D : K → K) (hD : IsDerivation D) : LogMap Kˣ K where
  toFun u := Multiplicative.ofAdd (unitLogDeriv D u)
  map_one' := by
    simpa using unitLogDeriv_one hD
  map_mul' := by
    intro u v
    rw [unitLogDeriv_mul hD]
    rfl

/-- 单位对数导数的整数幂法则：`ℓ(uⁿ) = n · ℓ(u)`。 -/
theorem unitLogDeriv_zpow {D : K → K} (hD : IsDerivation D) (u : Kˣ) (n : ℤ) :
    unitLogDeriv D (u ^ n) = (n : K) * unitLogDeriv D u := by
  have h := congrArg Multiplicative.toAdd (map_zpow (unitLogMap D hD) u n)
  simpa [unitLogMap, unitLogDeriv] using h

/-! ## 可实现单位与配对类 -/

/-- 可实现单位：其对数导数在当前域中确有原函数。 -/
noncomputable def realizableUnits (D : K → K) (hD : IsDerivation D) : Subgroup Kˣ where
  carrier := {u | ∃ x : K, D x = unitLogDeriv D u}
  one_mem' := by
    refine ⟨0, ?_⟩
    rw [hD.map_zero, unitLogDeriv_one hD]
  mul_mem' := by
    rintro u v ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x + y, ?_⟩
    rw [hD.map_add, hx, hy, unitLogDeriv_mul hD]
  inv_mem' := by
    rintro u ⟨x, hx⟩
    refine ⟨-x, ?_⟩
    rw [hD.map_neg, hx, unitLogDeriv_inv hD]

/-- 可实现单位的判定。 -/
@[simp]
theorem mem_realizableUnits {D : K → K} {hD : IsDerivation D} {u : Kˣ} :
    u ∈ realizableUnits D hD ↔ ∃ x : K, D x = unitLogDeriv D u :=
  Iff.rfl

/-- 为一个可实现单位选择一个原函数。 -/
noncomputable def realize (D : K → K) (hD : IsDerivation D)
    (u : realizableUnits D hD) : K :=
  Classical.choose u.2

/-- 所选原函数确实实现该单位的对数导数。 -/
theorem realize_spec (D : K → K) (hD : IsDerivation D) (u : realizableUnits D hD) :
    D (realize D hD u) = unitLogDeriv D (u : Kˣ) :=
  Classical.choose_spec u.2

/-- 配对类：原函数在 `K ⧸ C` 中的类。 -/
noncomputable def pairingClass (D : K → K) (hD : IsDerivation D)
    (u : realizableUnits D hD) : K ⧸ constantSubgroup D hD :=
  QuotientAddGroup.mk (realize D hD u)

/-- 商群中类为零的判定。 -/
theorem mk_eq_zero_iff {D : K → K} {hD : IsDerivation D} {x : K} :
    (QuotientAddGroup.mk x : K ⧸ constantSubgroup D hD) = 0 ↔
      x ∈ constantSubgroup D hD := by
  rw [show (0 : K ⧸ constantSubgroup D hD) =
    QuotientAddGroup.mk (0 : K) from rfl]
  rw [QuotientAddGroup.eq_iff_sub_mem]
  simp

/-- 导数相同则配对类相同：这就是 `λ` 的良定义性。 -/
theorem pairingClass_eq_of_deriv_eq {D : K → K} {hD : IsDerivation D} {x y : K}
    (h : D x = D y) :
    (QuotientAddGroup.mk x : K ⧸ constantSubgroup D hD) =
      QuotientAddGroup.mk y := by
  rw [QuotientAddGroup.eq_iff_sub_mem, mem_constantSubgroup, hD.map_sub, h, sub_self]

/-- 若 `x` 实现对应对数导数，则配对类就是 `x` 的类。 -/
theorem pairingClass_eq_mk_of_pair {D : K → K} {hD : IsDerivation D} {x : K}
    {u : realizableUnits D hD} (h : D x = unitLogDeriv D (u : Kˣ)) :
    pairingClass D hD u = QuotientAddGroup.mk x := by
  unfold pairingClass
  apply pairingClass_eq_of_deriv_eq
  rw [realize_spec D hD u, h]

/-- 配对类的单位元。 -/
theorem pairingClass_one (D : K → K) (hD : IsDerivation D) :
    pairingClass D hD 1 = 0 := by
  unfold pairingClass
  rw [mk_eq_zero_iff, mem_constantSubgroup, realize_spec D hD 1]
  simpa using unitLogDeriv_one hD

/-- 配对类的乘法加性：`λ(uv) = λ(u) + λ(v)`。 -/
theorem pairingClass_mul (D : K → K) (hD : IsDerivation D)
    (u v : realizableUnits D hD) :
    pairingClass D hD (u * v) = pairingClass D hD u + pairingClass D hD v := by
  unfold pairingClass
  rw [← QuotientAddGroup.mk_add]
  apply pairingClass_eq_of_deriv_eq
  rw [realize_spec D hD (u * v), hD.map_add,
    realize_spec D hD u, realize_spec D hD v]
  simpa using unitLogDeriv_mul hD (u : Kˣ) (v : Kˣ)

/-- 配对类作为 `Additive (H)` 到 `K ⧸ C` 的加法同态。 -/
noncomputable def classHom (D : K → K) (hD : IsDerivation D) :
    Additive (realizableUnits D hD) →+ K ⧸ constantSubgroup D hD where
  toFun u := pairingClass D hD u.toMul
  map_zero' := by
    simpa using pairingClass_one D hD
  map_add' := by
    intro u v
    simpa using pairingClass_mul D hD u.toMul v.toMul

/-- 配对类的整数幂法则。 -/
theorem pairingClass_zpow (D : K → K) (hD : IsDerivation D)
    (u : realizableUnits D hD) (n : ℤ) :
    pairingClass D hD (u ^ n) = n • pairingClass D hD u := by
  have h := map_zsmul (classHom D hD) n (Additive.ofMul u)
  simpa [classHom] using h

/-- `Additive.ofMul` 把有限乘积变成有限和。 -/
theorem _root_.Additive.ofMul_finset_prod {α : Type*} [CommMonoid α] {ι : Type*}
    (s : Finset ι) (f : ι → α) :
    Additive.ofMul (s.prod f) = s.sum (fun i => Additive.ofMul (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ofMul_mul, ih]

/-- 有限乘积的配对类等于各因子配对类的整数线性组合。 -/
theorem pairingClass_prod_zpow {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D)
    (Y : ι → realizableUnits D hD) (m : ι → ℤ) :
    pairingClass D hD (∏ i, Y i ^ m i) =
      ∑ i, m i • pairingClass D hD (Y i) := by
  have hsum : (∑ i, m i • Additive.ofMul (Y i)) =
      Additive.ofMul (∏ i, Y i ^ m i) := by
    rw [Additive.ofMul_finset_prod Finset.univ (fun i => Y i ^ m i)]
    exact Finset.sum_congr rfl fun i _ => (ofMul_zpow (m i) (Y i)).symm
  have hhom : classHom D hD (∑ i, m i • Additive.ofMul (Y i)) =
      ∑ i, m i • classHom D hD (Additive.ofMul (Y i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      map_zsmul (classHom D hD) (m i) (Additive.ofMul (Y i))
  calc
    pairingClass D hD (∏ i, Y i ^ m i)
        = classHom D hD (Additive.ofMul (∏ i, Y i ^ m i)) := rfl
    _ = classHom D hD (∑ i, m i • Additive.ofMul (Y i)) := by rw [← hsum]
    _ = ∑ i, m i • classHom D hD (Additive.ofMul (Y i)) := hhom
    _ = ∑ i, m i • pairingClass D hD (Y i) := rfl

/-- 配对乘积的类等于原函数整数组合的类。 -/
theorem pairingClass_prod_eq_mk_sum {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D)
    (x : ι → K) (Y : ι → realizableUnits D hD)
    (hpair : ∀ i, D (x i) = unitLogDeriv D (Y i : Kˣ)) (m : ι → ℤ) :
    pairingClass D hD (∏ i, Y i ^ m i) =
      QuotientAddGroup.mk (∑ i, m i • x i) := by
  rw [pairingClass_prod_zpow D hD Y m]
  rw [QuotientAddGroup.mk_sum (constantSubgroup D hD)]
  apply Finset.sum_congr rfl
  intro i _
  rw [QuotientAddGroup.mk_zsmul]
  rw [pairingClass_eq_mk_of_pair (D := D) (hD := hD) (h := hpair i)]

/-! ## 核与模常数同构 -/

/-- 常数单位子群：导数核中的乘法单位。 -/
def constantUnits (D : K → K) (hD : IsDerivation D) : Subgroup Kˣ where
  carrier := {u | D (u : K) = 0}
  one_mem' := by
    simpa using hD.map_one
  mul_mem' := by
    intro u v hu hv
    change D ((u : K) * (v : K)) = 0
    rw [hD.map_mul, hu, hv, zero_mul, zero_add, mul_zero]
  inv_mem' := by
    intro u hu
    have hℓ : unitLogDeriv D u = 0 := by
      unfold unitLogDeriv derivationLog
      rw [hu, zero_mul]
    have hℓinv : unitLogDeriv D u⁻¹ = 0 := by
      rw [unitLogDeriv_inv hD, hℓ, neg_zero]
    change D (((u⁻¹ : Kˣ) : K)) = 0
    calc
      D ((u⁻¹ : Kˣ) : K) = ((u⁻¹ : Kˣ) : K) * unitLogDeriv D u⁻¹ := by
        rw [unitLogDeriv, derivationLog_spec]
      _ = 0 := by rw [hℓinv, mul_zero]

/-- 常数单位的对数导数为零。 -/
theorem unitLogDeriv_of_constantUnit {D : K → K} (hD : IsDerivation D) {u : Kˣ}
    (hu : u ∈ constantUnits D hD) : unitLogDeriv D u = 0 := by
  unfold unitLogDeriv derivationLog
  rw [show D (u : K) = 0 from hu, zero_mul]

/-- 常数单位都是可实现的。 -/
theorem constantUnits_le_realizableUnits (D : K → K) (hD : IsDerivation D) :
    constantUnits D hD ≤ realizableUnits D hD := by
  intro u hu
  refine ⟨0, ?_⟩
  rw [hD.map_zero]
  exact (unitLogDeriv_of_constantUnit hD hu).symm

/-- 配对类为零，当且仅当底层单位的导数为零。 -/
theorem pairingClass_eq_zero_iff (D : K → K) (hD : IsDerivation D)
    (u : realizableUnits D hD) :
    pairingClass D hD u = 0 ↔ D ((u : Kˣ) : K) = 0 := by
  constructor
  · intro h
    have hu : realize D hD u ∈ constantSubgroup D hD := mk_eq_zero_iff.mp h
    have hℓ : unitLogDeriv D (u : Kˣ) = 0 := by
      rw [← realize_spec D hD u]
      exact hu
    calc
      D ((u : Kˣ) : K) = ((u : Kˣ) : K) * unitLogDeriv D (u : Kˣ) := by
        rw [unitLogDeriv, derivationLog_spec]
      _ = 0 := by rw [hℓ, mul_zero]
  · intro h
    unfold pairingClass
    rw [mk_eq_zero_iff, mem_constantSubgroup, realize_spec D hD u]
    exact unitLogDeriv_of_constantUnit hD h

/-- 常数单位作为可实现单位的子群。 -/
noncomputable def constantUnitsRealizable (D : K → K) (hD : IsDerivation D) :
    Subgroup (realizableUnits D hD) :=
  (constantUnits D hD).comap (realizableUnits D hD).subtype

/-- 常数单位在可实现单位中的成员判定。 -/
@[simp]
theorem mem_constantUnitsRealizable {D : K → K} {hD : IsDerivation D}
    {u : realizableUnits D hD} :
    u ∈ constantUnitsRealizable D hD ↔ (u : Kˣ) ∈ constantUnits D hD :=
  Iff.rfl

/-- 配对类为零与常数单位判定一致。 -/
theorem pairingClass_eq_zero_iff_mem_constantUnits (D : K → K) (hD : IsDerivation D)
    (u : realizableUnits D hD) :
    pairingClass D hD u = 0 ↔ (u : Kˣ) ∈ constantUnits D hD :=
  pairingClass_eq_zero_iff D hD u

/-- 配对映射 `λ`，取值为乘性记号下的 `K ⧸ C`。 -/
noncomputable def pairingLog (D : K → K) (hD : IsDerivation D) :
    realizableUnits D hD →* Multiplicative (K ⧸ constantSubgroup D hD) where
  toFun u := Multiplicative.ofAdd (pairingClass D hD u)
  map_one' := by
    show Multiplicative.ofAdd (pairingClass D hD 1) = 1
    rw [pairingClass_one]
    rfl
  map_mul' := by
    intro u v
    show Multiplicative.ofAdd (pairingClass D hD (u * v)) =
      Multiplicative.ofAdd (pairingClass D hD u) *
        Multiplicative.ofAdd (pairingClass D hD v)
    rw [pairingClass_mul]
    rfl

/-- `λ` 的核恰为常数单位。 -/
theorem pairingLog_ker (D : K → K) (hD : IsDerivation D) :
    (pairingLog D hD).ker = constantUnitsRealizable D hD := by
  ext u
  rw [MonoidHom.mem_ker, mem_constantUnitsRealizable]
  constructor
  · intro h
    have hclass : pairingClass D hD u = 0 := by
      have := congrArg Multiplicative.toAdd h
      simpa [pairingLog] using this
    exact (pairingClass_eq_zero_iff_mem_constantUnits D hD u).mp hclass
  · intro hu
    have hclass := (pairingClass_eq_zero_iff_mem_constantUnits D hD u).mpr hu
    show Multiplicative.ofAdd (pairingClass D hD u) = 1
    rw [hclass]
    rfl

/-- 第一同构：可实现单位模常数单位，同构于 `λ` 的像。 -/
noncomputable def quotientConstantEquivRange (D : K → K) (hD : IsDerivation D) :
    (realizableUnits D hD) ⧸ constantUnitsRealizable D hD ≃*
      (pairingLog D hD).range :=
  (QuotientGroup.quotientMulEquivOfEq (pairingLog_ker D hD).symm).trans
    (QuotientGroup.quotientKerEquivRange (pairingLog D hD))

/-! ## 有限配对关系判据 -/

/-- 有限配对关系判据：整数组合是常数，当且仅当对应乘法乘积是常数单位。 -/
theorem relation_iff {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D)
    (x : ι → K) (Y : ι → realizableUnits D hD)
    (hpair : ∀ i, D (x i) = unitLogDeriv D (Y i : Kˣ)) (m : ι → ℤ) :
    (∑ i, m i • x i) ∈ constantSubgroup D hD ↔
      (((∏ i, Y i ^ m i : realizableUnits D hD) : Kˣ) : K) ∈
        constantSubgroup D hD := by
  have hclass : pairingClass D hD (∏ i, Y i ^ m i) =
      QuotientAddGroup.mk (∑ i, m i • x i) :=
    pairingClass_prod_eq_mk_sum D hD x Y hpair m
  constructor
  · intro hsum
    have hzero : (QuotientAddGroup.mk (∑ i, m i • x i) :
        K ⧸ constantSubgroup D hD) = 0 := mk_eq_zero_iff.mpr hsum
    have hclasszero : pairingClass D hD (∏ i, Y i ^ m i) = 0 := by
      rw [hclass, hzero]
    exact mem_constantSubgroup.mpr ((pairingClass_eq_zero_iff D hD _).mp hclasszero)
  · intro hprod
    have hDprod : D (((∏ i, Y i ^ m i : realizableUnits D hD) : Kˣ) : K) = 0 :=
      mem_constantSubgroup.mp hprod
    have hclasszero : pairingClass D hD (∏ i, Y i ^ m i) = 0 :=
      (pairingClass_eq_zero_iff D hD _).mpr hDprod
    have hzero : (QuotientAddGroup.mk (∑ i, m i • x i) :
        K ⧸ constantSubgroup D hD) = 0 := by
      rw [← hclass, hclasszero]
    exact mk_eq_zero_iff.mp hzero

/-- 以乘法单位陈述的配对关系判据：`Σ mᵢxᵢ ∈ C` 当且仅当 `∏ yᵢ^mᵢ ∈ C^×`。 -/
theorem relation_iff_of_units {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D)
    (x : ι → K) (y : ι → Kˣ) (hy : ∀ i, y i ∈ realizableUnits D hD)
    (hpair : ∀ i, D (x i) = unitLogDeriv D (y i)) (m : ι → ℤ) :
    (∑ i, m i • x i) ∈ constantSubgroup D hD ↔
      ((∏ i, y i ^ m i : Kˣ) : K) ∈ constantSubgroup D hD := by
  have h := relation_iff D hD x (fun i => (⟨y i, hy i⟩ : realizableUnits D hD)) hpair m
  simpa using h

/-! ## 常数平移与重复方向 -/

/-- 加上常数不改变配对类。 -/
theorem mk_add_of_mem_constant {D : K → K} {hD : IsDerivation D} {x c : K}
    (hc : c ∈ constantSubgroup D hD) :
    (QuotientAddGroup.mk (x + c) : K ⧸ constantSubgroup D hD) =
      QuotientAddGroup.mk x := by
  rw [QuotientAddGroup.mk_add, mk_eq_zero_iff.mpr hc, add_zero]

/-- 常数平移不改变原函数所实现的配对。 -/
theorem pair_const_shift {D : K → K} (hD : IsDerivation D) {x c : K} {u : Kˣ}
    (hc : c ∈ constantSubgroup D hD) (hpair : D x = unitLogDeriv D u) :
    D (x + c) = unitLogDeriv D u := by
  rw [hD.map_add, hpair, mem_constantSubgroup.mp hc, add_zero]

/-- 配对 `(x, y)` 的重复方向：`(2x, y²)` 仍是配对，且配对类只按整数倍变化。 -/
theorem pair_double {D : K → K} (hD : IsDerivation D) {x : K} {u : Kˣ}
    (hpair : D x = unitLogDeriv D u) :
    D (2 • x) = unitLogDeriv D (u ^ (2 : ℤ)) := by
  rw [two_smul, hD.map_add, hpair, unitLogDeriv_zpow hD u 2]
  norm_num
  ring

/-- 配对类在平方下按 `2 •` 变化。 -/
theorem pairingClass_sq (D : K → K) (hD : IsDerivation D)
    (u : realizableUnits D hD) :
    pairingClass D hD (u ^ (2 : ℤ)) = (2 : ℤ) • pairingClass D hD u :=
  pairingClass_zpow D hD u 2

/-- 乘常数单位不改变对数导数。 -/
theorem unitLogDeriv_mul_constantUnit {D : K → K} (hD : IsDerivation D) {u v : Kˣ}
    (hu : u ∈ constantUnits D hD) :
    unitLogDeriv D (u * v) = unitLogDeriv D v := by
  rw [unitLogDeriv_mul hD, unitLogDeriv_of_constantUnit hD hu, zero_add]

/-- 常数单位在配对类中为零，乘上它不改变配对类。 -/
theorem pairingClass_mul_constantUnit (D : K → K) (hD : IsDerivation D)
    (u v : realizableUnits D hD) (hu : (u : Kˣ) ∈ constantUnits D hD) :
    pairingClass D hD (u * v) = pairingClass D hD v := by
  rw [pairingClass_mul, (pairingClass_eq_zero_iff_mem_constantUnits D hD u).mpr hu, zero_add]

/-- 同时做常数平移与常数单位缩放：`(x + c, u · y)` 与 `(x, y)` 有同一配对类。 -/
theorem pair_shift_scale {D : K → K} (hD : IsDerivation D) {x c : K} {u v : Kˣ}
    (hc : c ∈ constantSubgroup D hD) (hu : u ∈ constantUnits D hD)
    (hpair : D x = unitLogDeriv D v) :
    D (x + c) = unitLogDeriv D (u * v) := by
  rw [unitLogDeriv_mul_constantUnit hD hu]
  exact pair_const_shift hD hc hpair

end FormalDerivativeSchanuel
