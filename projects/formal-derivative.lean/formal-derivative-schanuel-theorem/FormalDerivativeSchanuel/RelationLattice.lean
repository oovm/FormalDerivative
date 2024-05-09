import FormalDerivativeSchanuel.Pairing

/-!
# 关系格：整数关系的乘法判据

对有限配对族 `(xᵢ, Yᵢ)`，定义整数关系格

```
L = { m : ι → ℤ | Σ mᵢ xᵢ ∈ C }.
```

本文件证明：

* `m ∈ L` 当且仅当 `∏ Yᵢ^{mᵢ} ∈ C`（同 `relation_iff`）；
* `L = ⊤` 当且仅当所有 `xᵢ` 都是常数。

这正是“先消去重复方向，再从乘法侧读出独立方向数”的整数格部分。
`r > 0` 的商维数计数留到后续微分形式模块，不在本文件声明。
-/

namespace FormalDerivativeSchanuel

open FormalDerivative

variable {K : Type*} [CommRing K]

/-- 有限配对族的整数关系格。 -/
def relationLattice {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D) (x : ι → K) :
    AddSubgroup (ι → ℤ) where
  carrier := {m | (∑ i, m i • x i) ∈ constantSubgroup D hD}
  zero_mem' := by
    change (∑ i, (0 : ι → ℤ) i • x i) ∈ constantSubgroup D hD
    rw [show (∑ i, (0 : ι → ℤ) i • x i) = 0 by simp]
    exact mem_constantSubgroup.mpr hD.map_zero
  add_mem' := by
    intro m n hm hn
    change (∑ i, (m + n) i • x i) ∈ constantSubgroup D hD
    have hsum : (∑ i, (m + n) i • x i) =
        (∑ i, m i • x i) + ∑ i, n i • x i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => add_zsmul (x i) (m i) (n i)
    rw [hsum]
    exact AddSubgroup.add_mem _ hm hn
  neg_mem' := by
    intro m hm
    change (∑ i, (-m) i • x i) ∈ constantSubgroup D hD
    have hsum : (∑ i, (-m) i • x i) = -∑ i, m i • x i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => neg_zsmul (x i) (m i)
    rw [hsum]
    exact AddSubgroup.neg_mem _ hm

/-- 关系格的成员判据：整数关系等价于对应乘法乘积是常数。 -/
theorem mem_relationLattice_iff {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D) (x : ι → K)
    (Y : ι → realizableUnits D hD)
    (hpair : ∀ i, D (x i) = unitLogDeriv D (Y i : Kˣ)) (m : ι → ℤ) :
    m ∈ relationLattice D hD x ↔
      (((∏ i, Y i ^ m i : realizableUnits D hD) : Kˣ) : K) ∈
        constantSubgroup D hD :=
  relation_iff D hD x Y hpair m

/-- 以乘法单位陈述的关系格成员判据。 -/
theorem mem_relationLattice_iff_units {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D) (x : ι → K) (y : ι → Kˣ)
    (hy : ∀ i, y i ∈ realizableUnits D hD)
    (hpair : ∀ i, D (x i) = unitLogDeriv D (y i)) (m : ι → ℤ) :
    m ∈ relationLattice D hD x ↔
      ((∏ i, y i ^ m i : Kˣ) : K) ∈ constantSubgroup D hD :=
  relation_iff_of_units D hD x y hy hpair m

/-- 关系格为全集，当且仅当所有坐标原函数都是常数。 -/
theorem relationLattice_eq_top_iff {ι : Type*} [Fintype ι]
    (D : K → K) (hD : IsDerivation D) (x : ι → K) :
    relationLattice D hD x = ⊤ ↔ ∀ i, x i ∈ constantSubgroup D hD := by
  constructor
  · intro h i
    classical
    have hm : (Function.update (0 : ι → ℤ) i 1) ∈ relationLattice D hD x := by
      rw [h]
      exact AddSubgroup.mem_top _
    change (∑ j, (Function.update (0 : ι → ℤ) i 1) j • x j) ∈
      constantSubgroup D hD at hm
    have hsum : (∑ j, (Function.update (0 : ι → ℤ) i 1) j • x j) = x i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Function.update_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rwa [hsum] at hm
  · intro hx
    rw [eq_top_iff]
    intro m _
    change (∑ i, m i • x i) ∈ constantSubgroup D hD
    classical
    refine Finset.induction_on (s := (Finset.univ : Finset ι)) ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.sum_insert ha]
      exact AddSubgroup.add_mem _
        (AddSubgroup.zsmul_mem _ (hx a) (m a)) ih

end FormalDerivativeSchanuel
