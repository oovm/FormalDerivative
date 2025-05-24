import FormalDerivativeRiemann.GeneralCubicBaseChange
import FormalDerivativeRiemann.GeneralCubicEuler
import Mathlib.FieldTheory.Finite.Extension

set_option maxHeartbeats 4000000
set_option autoImplicit false

/-!
# 常域塔的点数对齐

设 `k` 是奇特征有限域，`K3 = F_{q³}`，`L_r` 是 `K3` 的 `r` 次扩域。
本文件把 `L_r` 视作 `k`-代数（经复合 `k → K3 → L_r`），并用
`FiniteField.algEquivExtension` 得到 `k`-代数同构
`L_r ≃ₐ[k] F_{q^{3r}}`。于是曲线 `y²=f(x)` 在 `L_r` 上的点数等于在
`F_{q^{3r}}` 上的点数——这是常域基变换中
`N_r(K3) = N_{3r}(k)` 的关键。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]
variable (r : ℕ) [NeZero r]

noncomputable instance instCharPK3T : CharP (FiniteField.Extension k p 3) p :=
  (Algebra.charP_iff (ZMod p) (FiniteField.Extension k p 3) p).mp (ZMod.charP p)
noncomputable instance instCharPLrT :
    CharP (FiniteField.Extension (FiniteField.Extension k p 3) p r) p :=
  (Algebra.charP_iff (ZMod p) (FiniteField.Extension (FiniteField.Extension k p 3) p r) p).mp
    (ZMod.charP p)
noncomputable instance instFintypeK3T : Fintype (FiniteField.Extension k p 3) :=
  Fintype.ofFinite _
noncomputable instance instDecidableEqK3T : DecidableEq (FiniteField.Extension k p 3) :=
  Classical.decEq _
noncomputable instance instFintypeLrT :
    Fintype (FiniteField.Extension (FiniteField.Extension k p 3) p r) := Fintype.ofFinite _
noncomputable instance instDecidableEqLrT :
    DecidableEq (FiniteField.Extension (FiniteField.Extension k p 3) p r) := Classical.decEq _
noncomputable instance instFintypeM : Fintype (FiniteField.Extension k p (3 * r)) :=
  Fintype.ofFinite _
noncomputable instance instDecidableEqM : DecidableEq (FiniteField.Extension k p (3 * r)) :=
  Classical.decEq _

/-- **点数对齐**：`L_r` 上的点数（多项式取 `f_K3 = f.map (k → K3)`）
等于 `F_{q^{3r}}` 上的点数（多项式取 `f`）。 -/
theorem card_pts_tower_eq {f : k[X]} :
    (univ.filter (fun q : FiniteField.Extension (FiniteField.Extension k p 3) p r ×
        FiniteField.Extension (FiniteField.Extension k p 3) p r =>
        q.2 ^ 2 = aeval q.1 (f.map (algebraMap k (FiniteField.Extension k p 3))))).card
      = (univ.filter (fun q : FiniteField.Extension k p (3 * r) ×
          FiniteField.Extension k p (3 * r) =>
        q.2 ^ 2 = aeval q.1 f)).card := by
  classical
  -- 复合 `k`-代数结构
  letI : Algebra k (FiniteField.Extension (FiniteField.Extension k p 3) p r) :=
    ((algebraMap (FiniteField.Extension k p 3)
        (FiniteField.Extension (FiniteField.Extension k p 3) p r)).comp
      (algebraMap k (FiniteField.Extension k p 3))).toAlgebra
  haveI : IsScalarTower k (FiniteField.Extension k p 3)
      (FiniteField.Extension (FiniteField.Extension k p 3) p r) :=
    IsScalarTower.of_algebraMap_eq' rfl
  -- `[L_r : k] = 3r`
  have hfr : Module.finrank k
      (FiniteField.Extension (FiniteField.Extension k p 3) p r) = 3 * r := by
    haveI : Module.Finite k
        (FiniteField.Extension (FiniteField.Extension k p 3) p r) := .of_finite
    apply Nat.pow_right_injective (a := Nat.card k) (by
      rw [Nat.card_eq_fintype_card]
      have := Fintype.one_lt_card (α := k)
      omega)
    change Nat.card k ^ Module.finrank k
      (FiniteField.Extension (FiniteField.Extension k p 3) p r) = Nat.card k ^ (3 * r)
    rw [← Module.natCard_eq_pow_finrank (K := k)
      (V := FiniteField.Extension (FiniteField.Extension k p 3) p r)]
    rw [FiniteField.natCard_extension (k := FiniteField.Extension k p 3) (p := p) (n := r),
      FiniteField.natCard_extension (k := k) (p := p) (n := 3), Nat.pow_mul]
  let e : FiniteField.Extension (FiniteField.Extension k p 3) p r ≃ₐ[k]
      FiniteField.Extension k p (3 * r) :=
    FiniteField.algEquivExtension (k := k) (p := p) (n := 3 * r)
      (FiniteField.Extension (FiniteField.Extension k p 3) p r) hfr
  -- 第一步：把 `aeval`（`K3`-多项式）改写成 `k`-多项式的 `.eval`
  have h1 : (univ.filter (fun q : FiniteField.Extension (FiniteField.Extension k p 3) p r ×
        FiniteField.Extension (FiniteField.Extension k p 3) p r =>
        q.2 ^ 2 = aeval q.1 (f.map (algebraMap k (FiniteField.Extension k p 3)))))
      = (univ.filter (fun q : FiniteField.Extension (FiniteField.Extension k p 3) p r ×
          FiniteField.Extension (FiniteField.Extension k p 3) p r =>
        q.2 ^ 2 = (f.map (algebraMap k
          (FiniteField.Extension (FiniteField.Extension k p 3) p r))).eval q.1)) := by
    apply Finset.filter_congr
    intro q _
    congr 1
    rw [← eval_map_algebraMap]
    rw [Polynomial.map_map]
    rfl
  rw [h1]
  -- 第二步：沿 `k`-代数同构搬运
  rw [card_pts_map_ringEquiv e.toRingEquiv (f.map (algebraMap k
    (FiniteField.Extension (FiniteField.Extension k p 3) p r)))]
  -- 第三步：同构把 `k`-系数对齐
  have hpoly : (f.map (algebraMap k
        (FiniteField.Extension (FiniteField.Extension k p 3) p r))).map e.toRingHom
      = f.map (algebraMap k (FiniteField.Extension k p (3 * r))) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext (fun c => e.commutes c)
  rw [hpoly]
  simp only [eval_map_algebraMap]

/-- **Euler 系数的常域对齐**：`BQ` 在三次常域扩张上后移一级。 -/
theorem BQ_tower_eq {f : k[X]} (hk : ringChar k ≠ 2) :
    BQ (chiResC (f.map (algebraMap k (FiniteField.Extension k p 3)))) r
      = BQ (chiResC f) (3 * r) := by
  classical
  have hcardL : Fintype.card (FiniteField.Extension (FiniteField.Extension k p 3) p r)
      = Fintype.card k ^ (3 * r) := by
    rw [Fintype.card_eq_nat_card,
      FiniteField.natCard_extension (k := FiniteField.Extension k p 3) (p := p) (n := r),
      FiniteField.natCard_extension (k := k) (p := p) (n := 3),
      ← Nat.card_eq_fintype_card, Nat.pow_mul]
  have hcardM : Fintype.card (FiniteField.Extension k p (3 * r))
      = Fintype.card k ^ (3 * r) := by
    rw [Fintype.card_eq_nat_card,
      FiniteField.natCard_extension (k := k) (p := p) (n := 3 * r),
      ← Nat.card_eq_fintype_card]
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hcardL3 : Fintype.card (FiniteField.Extension (FiniteField.Extension k p 3) p r)
      = Fintype.card (FiniteField.Extension k p 3) ^ r := by
    rw [Fintype.card_eq_nat_card,
      FiniteField.natCard_extension (k := FiniteField.Extension k p 3) (p := p) (n := r),
      ← Nat.card_eq_fintype_card]
  have hk3 : ringChar (FiniteField.Extension k p 3) ≠ 2 := by
    rw [← Algebra.ringChar_eq k (FiniteField.Extension k p 3)]
    exact hk
  have hL := Naff_aeval_sub_card_eq_BQ
    (k := FiniteField.Extension k p 3)
    (K := FiniteField.Extension (FiniteField.Extension k p 3) p r)
    (f := f.map (algebraMap k (FiniteField.Extension k p 3))) r hr hk3 hcardL3
  have hM := Naff_aeval_sub_card_eq_BQ (k := k)
    (K := FiniteField.Extension k p (3 * r)) (f := f) (3 * r) (by omega) hk hcardM
  have hpts := card_pts_tower_eq (k := k) (p := p) (r := r) (f := f)
  rw [← hL, ← hM]
  rw [hpts, hcardL, hcardM]

/-- `AQ (chiResC f) n` 是整数（经 `ℂ` 的整系数和）。 -/
theorem AQ_chiResC_int (f : k[X]) (n : ℕ) :
    ∃ z : ℤ, AQ (chiResC f) n = (z : ℂ) := by
  classical
  refine ⟨∑ P ∈ monicFinsetQ (k := k) n, chiRes f P, ?_⟩
  rw [AQ, Int.cast_sum]
  exact Finset.sum_congr rfl (fun P _ => rfl)

/-- 三次扩张上分裂情形的二次 Euler 系数：`B_2 = 2#K − B_1²`。 -/
theorem BQ_two_split_of_cubic {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra k K] (hcard : Fintype.card K = Fintype.card k ^ 3)
    {f : k[X]} (hf : f.Monic) (hirr : Irreducible f) (hdeg : f.natDegree = 3)
    (hkK : ringChar K ≠ 2) :
    BQ (chiResC (f.map (algebraMap k K))) 2
      = 2 * (Fintype.card K : ℂ) - (BQ (chiResC (f.map (algebraMap k K))) 1) ^ 2 := by
  classical
  obtain ⟨ra, rb, rc, hab, hac, hbc, hfac⟩ := exists_roots_cubic hcard hf hirr hdeg
  have hchi : chiResC (f.map (algebraMap k K)) = chiQCabc ra rb rc := by
    rw [hfac]
    funext P
    exact chiResC_split ra rb rc P
  rw [hchi, show BQ (chiQCabc ra rb rc) 2
        = 2 * (Fintype.card K : ℂ) - (Sf ra rb rc : ℂ) ^ 2 from
      BQabc_two hab hac hbc hkK,
    show BQ (chiQCabc ra rb rc) 1 = (Sf ra rb rc : ℂ) from BQabc_one ra rb rc]

/-- **不可约情形的立方约束**：`A_2(k)³ = q³`。 -/
theorem A2_cube_eq (p : ℕ) [Fact p.Prime] [CharP k p] {f : k[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 3) (hirr : Irreducible f) (hk : ringChar k ≠ 2) :
    (AQ (chiResC f) 2) ^ 3 = (Fintype.card k : ℂ) ^ 3 := by
  classical
  have hχ1 : chiResC f 1 = 1 := chiResC_one f
  have hχmul : ∀ P Q : k[X], chiResC f (P * Q) = chiResC f P * chiResC f Q :=
    fun P Q => chiResC_mul f P Q (by rw [hdeg]; norm_num)
  have hA3 : ∀ n : ℕ, 3 ≤ n → AQ (chiResC f) n = 0 :=
    fun n hn => AQ_eq_zero_of_cubic hf hdeg hk n hn
  have hk3 : ringChar (FiniteField.Extension k p 3) ≠ 2 := by
    rw [← Algebra.ringChar_eq k (FiniteField.Extension k p 3)]
    exact hk
  have hcard3nat : Fintype.card (FiniteField.Extension k p 3) = Fintype.card k ^ 3 := by
    rw [Fintype.card_eq_nat_card,
      FiniteField.natCard_extension (k := k) (p := p) (n := 3),
      ← Nat.card_eq_fintype_card]
  have hsplit := BQ_two_split_of_cubic (k := k) (K := FiniteField.Extension k p 3)
    hcard3nat hf hirr hdeg hk3
  have h1 : BQ (chiResC (f.map (algebraMap k (FiniteField.Extension k p 3)))) 1
      = BQ (chiResC f) 3 := by
    have := BQ_tower_eq (k := k) (p := p) (r := 1) (f := f) hk
    simpa using this
  have h2 : BQ (chiResC (f.map (algebraMap k (FiniteField.Extension k p 3)))) 2
      = BQ (chiResC f) 6 := by
    have := BQ_tower_eq (k := k) (p := p) (r := 2) (f := f) hk
    simpa using this
  have hcard3 : (Fintype.card (FiniteField.Extension k p 3) : ℂ) =
      (Fintype.card k : ℂ) ^ 3 := by
    rw [hcard3nat]
    push_cast
    ring
  have hmain : BQ (chiResC f) 6
      = 2 * (Fintype.card k : ℂ) ^ 3 - (BQ (chiResC f) 3) ^ 2 := by
    rw [← h2, hsplit, h1, hcard3]
  have hB1 : BQ (chiResC f) 1 = AQ (chiResC f) 1 := BQ_gen_one hχ1 hχmul
  have hB2 : BQ (chiResC f) 2
      = 2 * AQ (chiResC f) 2 - (AQ (chiResC f) 1) ^ 2 := BQ_gen_two hχ1 hχmul
  have hB3 : BQ (chiResC f) 3
      = -AQ (chiResC f) 1 * BQ (chiResC f) 2 - AQ (chiResC f) 2 * BQ (chiResC f) 1 :=
    BQ_gen_recurrence hχ1 hχmul hA3 1 (by norm_num)
  have hB4 : BQ (chiResC f) 4
      = -AQ (chiResC f) 1 * BQ (chiResC f) 3 - AQ (chiResC f) 2 * BQ (chiResC f) 2 :=
    BQ_gen_recurrence hχ1 hχmul hA3 2 (by norm_num)
  have hB5 : BQ (chiResC f) 5
      = -AQ (chiResC f) 1 * BQ (chiResC f) 4 - AQ (chiResC f) 2 * BQ (chiResC f) 3 :=
    BQ_gen_recurrence hχ1 hχmul hA3 3 (by norm_num)
  have hB6 : BQ (chiResC f) 6
      = -AQ (chiResC f) 1 * BQ (chiResC f) 5 - AQ (chiResC f) 2 * BQ (chiResC f) 4 :=
    BQ_gen_recurrence hχ1 hχmul hA3 4 (by norm_num)
  rw [hB6, hB5, hB4, hB3, hB2, hB1] at hmain
  have h2a : 2 * AQ (chiResC f) 2 ^ 3 = 2 * (Fintype.card k : ℂ) ^ 3 := by
    linear_combination hmain
  linear_combination (1 / 2 : ℂ) * h2a

/-- **不可约情形的二次系数**：`A_2 = q`。 -/
theorem A2_eq_card (p : ℕ) [Fact p.Prime] [CharP k p] {f : k[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 3) (hirr : Irreducible f) (hk : ringChar k ≠ 2) :
    AQ (chiResC f) 2 = (Fintype.card k : ℂ) := by
  classical
  obtain ⟨z, hz⟩ := AQ_chiResC_int f 2
  have hcube := A2_cube_eq p hf hdeg hirr hk
  rw [hz] at hcube ⊢
  have hcubeZ : z ^ 3 = (Fintype.card k : ℤ) ^ 3 := by
    apply Int.cast_injective (α := ℂ)
    push_cast
    exact hcube
  have hzq : z = (Fintype.card k : ℤ) :=
    (Odd.pow_injective (R := ℤ) (n := 3) (by decide)) hcubeZ
  rw [hzq]
  push_cast
  ring

end FormalDerivativeRiemann
