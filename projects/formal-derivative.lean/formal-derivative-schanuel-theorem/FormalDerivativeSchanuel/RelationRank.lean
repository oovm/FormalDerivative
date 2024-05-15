import FormalDerivativeSchanuel.Pairing
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# 关系空间与有效秩

在特征零域 `K` 上，常数子群 `ker D` 不仅是加法子群，还是 `ℚ`-子空间。
本文件把配对类放进 `ℚ`-向量空间 `K ⧸ ker D`，并定义：

* `classLinearMap`：把有理系数向量 `q` 送到 `∑ qᵢ • [xᵢ]`；
* `relationSpace`：其核，即模常数的有理线性关系空间；
* `pairingSpan`：配对类张成的子空间；
* `pairingRank`：该子空间的维数，即问题中的 `r`。

主要结论：

* `intRelation_mem_relationSpace_iff`：整数关系向量属于关系空间，当且仅当
  `∑ mᵢxᵢ ∈ C`，这就是配对判据在秩语言下的形式；
* `pairingRank_add_finrank_relation`：`r + dim(关系空间) = 配对数`。

本文件不证明 Ax 下界；它只把下界中的 `r` 与整数关系格接起来。
重复方向 `(2xᵢ,yᵢ²)` 的秩不变性留待后续微分形式模块，此处不声明。
-/

namespace FormalDerivativeSchanuel

open FormalDerivative

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]

/-! ## 裸导子的有理线性 -/

/-- 导子杀死自然数。 -/
theorem derivation_natCast {D : K → K} (hD : IsDerivation D) (n : ℕ) :
    D (n : K) = 0 := by
  induction n with
  | zero => simpa using hD.map_zero
  | succ n ih =>
      rw [Nat.cast_succ, hD.map_add, ih, hD.map_one, zero_add]

/-- 导子杀死整数。 -/
theorem derivation_intCast {D : K → K} (hD : IsDerivation D) (n : ℤ) :
    D (n : K) = 0 := by
  induction n using Int.induction_on with
  | zero => simpa using hD.map_zero
  | succ n ih =>
      rw [Int.cast_add, Int.cast_one, hD.map_add, ih, hD.map_one, zero_add]
  | pred n ih =>
      rw [Int.cast_sub, Int.cast_one, hD.map_sub, ih, hD.map_one, sub_zero]

/-- 非零自然数在特征零域中的逆被导子杀死。 -/
theorem derivation_inv_nat {D : K → K} (hD : IsDerivation D) (n : ℕ)
    (hn : (n : K) ≠ 0) : D ((n : K)⁻¹) = 0 := by
  have h := hD.map_mul (n : K) ((n : K)⁻¹)
  rw [mul_inv_cancel₀ hn, hD.map_one, derivation_natCast hD n, zero_mul, zero_add] at h
  calc
    D ((n : K)⁻¹) = ((n : K)⁻¹ * (n : K)) * D ((n : K)⁻¹) := by
      rw [inv_mul_cancel₀ hn, one_mul]
    _ = (n : K)⁻¹ * ((n : K) * D ((n : K)⁻¹)) := by ring
    _ = 0 := by rw [← h]; ring

/-- 导子杀死有理数。 -/
theorem derivation_algebraMap_rat {D : K → K} (hD : IsDerivation D) (q : ℚ) :
    D (algebraMap ℚ K q) = 0 := by
  have hden : ((q.den : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  rw [show q = (q.num : ℚ) / (q.den : ℚ) from (Rat.num_div_den q).symm, map_div₀,
    _root_.map_intCast (algebraMap ℚ K) q.num, _root_.map_natCast (algebraMap ℚ K) q.den,
    div_eq_mul_inv, hD.map_mul, derivation_intCast hD q.num,
    derivation_inv_nat hD q.den hden, zero_mul, zero_add, mul_zero]

/-- 裸导子在特征零域上是 `ℚ`-线性的。 -/
theorem derivation_rat_smul {D : K → K} (hD : IsDerivation D) (q : ℚ) (x : K) :
    D (q • x) = q • D x := by
  rw [Algebra.smul_def, hD.map_mul, derivation_algebraMap_rat hD q, zero_mul, zero_add]
  rw [Algebra.smul_def]

/-! ## 常数子模与配对类的向量空间结构 -/

/-- 常数子群作为 `ℚ`-子空间。 -/
noncomputable def constantSubmodule (D : K → K) (hD : IsDerivation D) : Submodule ℚ K where
  carrier := {c | D c = 0}
  zero_mem' := hD.map_zero
  add_mem' := by
    intro a b ha hb
    have ha' : D a = 0 := ha
    have hb' : D b = 0 := hb
    change D (a + b) = 0
    rw [hD.map_add, ha', hb', add_zero]
  smul_mem' := by
    intro q c hc
    change D (q • c) = 0
    rw [derivation_rat_smul hD, hc]
    simp

/-- 常数子模的加法子群就是 `constantSubgroup`。 -/
theorem constantSubmodule_toAddSubgroup (D : K → K) (hD : IsDerivation D) :
    (constantSubmodule D hD).toAddSubgroup = constantSubgroup D hD :=
  rfl

/-- 常数子模的成员判定。 -/
@[simp]
theorem mem_constantSubmodule {D : K → K} {hD : IsDerivation D} {c : K} :
    c ∈ constantSubmodule D hD ↔ D c = 0 :=
  Iff.rfl

/-- 配对类，取值于 `ℚ`-向量空间商 `K ⧸ ker D`。 -/
noncomputable def pairingClassQ (D : K → K) (hD : IsDerivation D)
    (u : realizableUnits D hD) : K ⧸ constantSubmodule D hD :=
  Submodule.Quotient.mk (realize D hD u)

/-- 两个商结构给出同一个配对类。 -/
theorem pairingClassQ_eq_pairingClass (D : K → K) (hD : IsDerivation D)
    (u : realizableUnits D hD) :
    pairingClassQ D hD u = pairingClass D hD u :=
  rfl

/-- 在 `ℚ`-商中，配对类仍然由原函数给出。 -/
theorem pairingClassQ_eq_mk_of_pair {D : K → K} {hD : IsDerivation D} {x : K}
    {u : realizableUnits D hD} (h : D x = unitLogDeriv D (u : Kˣ)) :
    pairingClassQ D hD u =
      (Submodule.Quotient.mk x : K ⧸ constantSubmodule D hD) :=
  pairingClass_eq_mk_of_pair (D := D) (hD := hD) (h := h)

/-- 在 `ℚ`-商中，整数倍与有理数标量一致。 -/
theorem ratCast_smul_quotient (D : K → K) (hD : IsDerivation D) (m : ℤ)
    (z : K ⧸ constantSubmodule D hD) :
    (m : ℚ) • z = m • z :=
  Int.cast_smul_eq_zsmul ℚ m z

/-- 把有理系数向量送到配对类的线性组合。 -/
noncomputable def classLinearMap {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D) (Y : ι → realizableUnits D hD) :
    (ι → ℚ) →ₗ[ℚ] K ⧸ constantSubmodule D hD where
  toFun q := ∑ i, q i • pairingClassQ D hD (Y i)
  map_add' q r := by
    simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a q := by
    simp [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- 模常数的有理关系空间。 -/
noncomputable def relationSpace {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D) (Y : ι → realizableUnits D hD) :
    Submodule ℚ (ι → ℚ) :=
  LinearMap.ker (classLinearMap D hD Y)

/-- 关系空间的成员判定。 -/
theorem mem_relationSpace_iff {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D) (Y : ι → realizableUnits D hD) (q : ι → ℚ) :
    q ∈ relationSpace D hD Y ↔ ∑ i, q i • pairingClassQ D hD (Y i) = 0 := by
  rw [relationSpace, LinearMap.mem_ker]
  rfl

/-- 配对类张成的子空间。 -/
noncomputable def pairingSpan {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D) (Y : ι → realizableUnits D hD) :
    Submodule ℚ (K ⧸ constantSubmodule D hD) :=
  LinearMap.range (classLinearMap D hD Y)

/-- 有效秩 `r`：配对类张成子空间的维数。 -/
noncomputable def pairingRank {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D) (Y : ι → realizableUnits D hD) : ℕ :=
  Module.finrank ℚ (pairingSpan D hD Y)

/-- 秩—零化度：`r + dim(关系空间) = 配对数`。 -/
theorem pairingRank_add_finrank_relation {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D) (Y : ι → realizableUnits D hD) :
    pairingRank D hD Y + Module.finrank ℚ (relationSpace D hD Y) = Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker (classLinearMap D hD Y)
  rw [Module.finrank_pi] at h
  change Module.finrank ℚ ↥(pairingSpan D hD Y) +
    Module.finrank ℚ ↥(relationSpace D hD Y) = Fintype.card ι
  exact h

/-! ## 整数关系与配对判据 -/

/-- 整数关系向量属于关系空间，当且仅当对应加法组合是常数。 -/
theorem intRelation_mem_relationSpace_iff {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D)
    (x : ι → K) (Y : ι → realizableUnits D hD)
    (hpair : ∀ i, D (x i) = unitLogDeriv D (Y i : Kˣ)) (m : ι → ℤ) :
    (fun i => (m i : ℚ)) ∈ relationSpace D hD Y ↔
      (∑ i, m i • x i) ∈ constantSubgroup D hD := by
  rw [mem_relationSpace_iff]
  have hclass : (∑ i, (m i : ℚ) • pairingClassQ D hD (Y i)) =
      QuotientAddGroup.mk (∑ i, m i • x i) := by
    rw [QuotientAddGroup.mk_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pairingClassQ_eq_mk_of_pair (D := D) (hD := hD) (h := hpair i)]
    change (m i : ℚ) • (Submodule.Quotient.mk (x i) : K ⧸ constantSubmodule D hD) =
      Submodule.Quotient.mk (m i • x i)
    rw [ratCast_smul_quotient, Submodule.Quotient.mk_smul]
  rw [hclass]
  exact mk_eq_zero_iff

end FormalDerivativeSchanuel
