import FormalDerivativeRiemann.GeneralCubicBaseChange
import FormalDerivativeRiemann.GeneralCubicEuler
import Mathlib.FieldTheory.Finite.Extension

set_option maxHeartbeats 4000000
set_option autoImplicit false

/-!
# 任意次常域扩张的塔对齐

`GeneralCubicBaseChangeTower.BQ_tower_eq` 只覆盖 `N = 3` 的常域扩张。本文件把中间域换成
任意的有限 `k`-代数 `K`（`#K = #k^N`），证明

`BQ (chiResC (f.map (k → K))) r = BQ (chiResC f) (N * r)`，

即：常域扩张 `N` 次后，Euler 系数在层数上乘以 `N`。

用途：块 B 把分裂情形的首项系数 `|A_{2g}| = q^g`（`SplitLead.AQ_split_abs`）沿常域扩张
搬回任意基域——分裂证书在扩张域上给出，塔对齐把扩张域上的 `A_{2g}` 与基域上的
`B_{N·j}` 对齐。

* `card_pts_tower_eq_gen`：点数的塔对齐（任意 `N`）；
* `BQ_tower_eq_gen`：Euler 系数的塔对齐（任意 `N`）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

noncomputable instance instFintypeExtensionGen (K : Type*) [Field K] [Fintype K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (r : ℕ) [NeZero r] :
    Fintype (FiniteField.Extension K p r) := Fintype.ofFinite _

noncomputable instance instDecidableEqExtensionGen (K : Type*) [Field K] [Fintype K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (r : ℕ) [NeZero r] :
    DecidableEq (FiniteField.Extension K p r) := Classical.decEq _

noncomputable instance instCharPExtensionGen (K : Type*) [Field K] [Fintype K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (r : ℕ) [NeZero r] :
    CharP (FiniteField.Extension K p r) p :=
  (Algebra.charP_iff (ZMod p) (FiniteField.Extension K p r) p).mp (ZMod.charP p)

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **通用塔点数对齐**：中间域 `K`（`#K = #k^N`）的 `r` 次扩张上的点数等于
`k` 的 `N*r` 次扩张上的点数。 -/
theorem card_pts_tower_eq_gen (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra k K] [CharP K p] {N : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card k ^ N) (r : ℕ) [NeZero r] {f : k[X]} :
    (univ.filter (fun q : FiniteField.Extension K p r × FiniteField.Extension K p r =>
        q.2 ^ 2 = aeval q.1 (f.map (algebraMap k K)))).card
      = (univ.filter (fun q : FiniteField.Extension k p (N * r) ×
          FiniteField.Extension k p (N * r) =>
        q.2 ^ 2 = aeval q.1 f)).card := by
  classical
  -- 复合 `k`-代数结构
  letI : Algebra k (FiniteField.Extension K p r) :=
    ((algebraMap K (FiniteField.Extension K p r)).comp
      (algebraMap k K)).toAlgebra
  haveI : IsScalarTower k K (FiniteField.Extension K p r) :=
    IsScalarTower.of_algebraMap_eq' rfl
  -- `[L_r : k] = N*r`
  have hfr : Module.finrank k (FiniteField.Extension K p r) = N * r := by
    haveI : Module.Finite k (FiniteField.Extension K p r) := .of_finite
    apply Nat.pow_right_injective (a := Nat.card k) (by
      rw [Nat.card_eq_fintype_card]
      have := Fintype.one_lt_card (α := k)
      omega)
    change Nat.card k ^ Module.finrank k (FiniteField.Extension K p r)
      = Nat.card k ^ (N * r)
    rw [← Module.natCard_eq_pow_finrank (K := k)
      (V := FiniteField.Extension K p r)]
    rw [FiniteField.natCard_extension (k := K) (p := p) (n := r),
      show Nat.card K = Nat.card k ^ N by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardK],
      Nat.pow_mul]
  let e : FiniteField.Extension K p r ≃ₐ[k]
      FiniteField.Extension k p (N * r) :=
    FiniteField.algEquivExtension (k := k) (p := p) (n := N * r)
      (FiniteField.Extension K p r) hfr
  -- 第一步：把 `aeval`（`K`-多项式）改写成 `k`-多项式的 `.eval`
  have h1 : (univ.filter (fun q : FiniteField.Extension K p r ×
        FiniteField.Extension K p r =>
        q.2 ^ 2 = aeval q.1 (f.map (algebraMap k K))))
      = (univ.filter (fun q : FiniteField.Extension K p r ×
          FiniteField.Extension K p r =>
        q.2 ^ 2 = (f.map (algebraMap k
          (FiniteField.Extension K p r))).eval q.1)) := by
    apply Finset.filter_congr
    intro q _
    congr 1
    rw [← eval_map_algebraMap]
    rw [Polynomial.map_map]
    rfl
  rw [h1]
  -- 第二步：沿 `k`-代数同构搬运
  rw [card_pts_map_ringEquiv e.toRingEquiv (f.map (algebraMap k
    (FiniteField.Extension K p r)))]
  -- 第三步：同构把 `k`-系数对齐
  have hpoly : (f.map (algebraMap k
        (FiniteField.Extension K p r))).map e.toRingHom
      = f.map (algebraMap k (FiniteField.Extension k p (N * r))) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext (fun c => e.commutes c)
  rw [hpoly]
  simp only [eval_map_algebraMap]

/-- **Euler 系数的通用塔对齐**：`BQ` 在 `N` 次常域扩张上后移一级。 -/
theorem BQ_tower_eq_gen (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra k K] [CharP K p] {N : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card k ^ N)
    (hk : ringChar k ≠ 2) (r : ℕ) [NeZero r] {f : k[X]} :
    BQ (chiResC (f.map (algebraMap k K))) r = BQ (chiResC f) (N * r) := by
  classical
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hNr : 1 ≤ N * r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N * r))
  have hcardL : Fintype.card (FiniteField.Extension K p r)
      = Fintype.card k ^ (N * r) := by
    rw [Fintype.card_eq_nat_card,
      FiniteField.natCard_extension (k := K) (p := p) (n := r),
      show Nat.card K = Nat.card k ^ N by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardK],
      ← Nat.card_eq_fintype_card, Nat.pow_mul]
  have hcardM : Fintype.card (FiniteField.Extension k p (N * r))
      = Fintype.card k ^ (N * r) := by
    rw [Fintype.card_eq_nat_card,
      FiniteField.natCard_extension (k := k) (p := p) (n := N * r),
      ← Nat.card_eq_fintype_card]
  have hcardL3 : Fintype.card (FiniteField.Extension K p r)
      = Fintype.card K ^ r := by
    rw [Fintype.card_eq_nat_card,
      FiniteField.natCard_extension (k := K) (p := p) (n := r),
      ← Nat.card_eq_fintype_card]
  have hkK : ringChar K ≠ 2 := by
    rw [← Algebra.ringChar_eq k K]
    exact hk
  have hL := Naff_aeval_sub_card_eq_BQ (k := K) (K := FiniteField.Extension K p r)
    (f := f.map (algebraMap k K)) r hr hkK hcardL3
  have hM := Naff_aeval_sub_card_eq_BQ (k := k) (K := FiniteField.Extension k p (N * r))
    (f := f) (N * r) hNr hk hcardM
  have hpts := card_pts_tower_eq_gen (k := k) (p := p) K hcardK r (f := f)
  rw [← hL, ← hM]
  rw [hpts, hcardL, hcardM]

end FormalDerivativeRiemann
