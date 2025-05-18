import FormalDerivativeParity.Problems.TripleSieveTruncated

/-!
# 小因子截断筛的显式下界

`TripleSieveTruncated` 给出了小因子筛的精确计数。本模块把它收成一个显式下界：

对每个首一 `H`、`deg H = h`，取 `S_z` 为所有次数 `≤ z` 的首一不可约模。
若 `∑_{L∈S_z} deg L ≤ h`，则两半同时避开 `S_z` 的三元组数至少为

`3^(3h-1) / (10^6 * (z+1)^2)`。

证明分解为三步：

* `prod_smallIrred_Icc`：按次数把 `∏_{L∈S_z}` 重排为 `∏_{e=1}^{z}`；
* `localDensityBase`／`smallLocalProduct`：每个模的局部因子至少是
  `1 - 2/3^(deg L)`，乘积不超过 `∏_{e=1}^{z} (1 - 2/3^e)^(I_3(e))`；
* `smallLocalProduct_lower`：用 Bernoulli 不等式 `(1-x)^n ≥ 1-nx` 与
  `e * I_3(e) ≤ 3^e`，把 `e ≥ 3` 的因子压成 `1 - 2/e`；乘积望远镜求和得
  `∏_{e=3}^{z}(1-2/e) = 2/(z(z-1))`，从而得到 `1/(10^6 (z+1)^2)`。

这是“无小因子”一侧的量化版本；它仍不声称两半不可约。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators Classical

/-- 基础的局部密度因子 `1 - 2 / 3^e`。 -/
noncomputable def localDensityBase (e : ℕ) : ℚ := 1 - 2 / (3 : ℚ) ^ e

lemma localDensityBase_pos {e : ℕ} (he : 1 ≤ e) : 0 < localDensityBase e := by
  have h3 : (0 : ℚ) < 3 ^ e := by positivity
  have h3ge_nat : 3 ^ 1 ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have h3ge : (3 : ℚ) ≤ 3 ^ e := by exact_mod_cast h3ge_nat
  have hlt : 2 / (3 : ℚ) ^ e < 1 := by
    rw [div_lt_iff₀ h3]
    nlinarith
  unfold localDensityBase
  linarith

/-- 单个次数的 Bernoulli 型下界：`e ≥ 3` 时
`1 - 2/e ≤ (1 - 2/3^e)^(I_3(e))`。 -/
lemma localDensityBase_pow_ge {e : ℕ} (he : 3 ≤ e) :
    1 - 2 / (e : ℚ) ≤ localDensityBase e ^ irredCount e := by
  have he0 : (0 : ℚ) < e := by exact_mod_cast (by omega : 0 < e)
  have h3 : (0 : ℚ) < 3 ^ e := by positivity
  have h3ge : (1 : ℚ) ≤ 3 ^ e := by
    exact_mod_cast Nat.one_le_pow e 3 (by norm_num)
  have hbern :
      1 + (irredCount e : ℚ) * (-(2 / 3 ^ e)) ≤ (1 + -(2 / 3 ^ e)) ^ irredCount e := by
    refine one_add_mul_le_pow ?_ _
    rw [neg_le_neg_iff, div_le_iff₀ h3]
    nlinarith
  have h1 : (e : ℚ) * irredCount e ≤ 3 ^ e := by
    exact_mod_cast irredCount_mul_le e
  have hle : (irredCount e : ℚ) * (2 / 3 ^ e) ≤ 2 / e := by
    rw [show (irredCount e : ℚ) * (2 / 3 ^ e) = ((irredCount e : ℚ) * 2) / 3 ^ e by ring]
    rw [div_le_div_iff₀ h3 he0]
    nlinarith [h1]
  calc 1 - 2 / (e : ℚ)
      ≤ 1 - (irredCount e : ℚ) * (2 / 3 ^ e) := by linarith
    _ = 1 + (irredCount e : ℚ) * (-(2 / 3 ^ e)) := by ring
    _ ≤ (1 + -(2 / 3 ^ e)) ^ irredCount e := hbern
    _ = localDensityBase e ^ irredCount e := by
        unfold localDensityBase
        congr 1
        ring

/-- 次数 `0` 没有首一不可约多项式。 -/
theorem irredCount_zero : irredCount 0 = 0 := by
  classical
  unfold irredCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  have hp : p.1 = 1 := eq_one_of_monic_natDegree_zero p.2.1 p.2.2
  rw [hp]
  exact not_irreducible_one

/-- 按次数重排小因子筛组的乘积。 -/
theorem prod_smallIrred (z : ℕ) (g : ℕ → ℚ) :
    ∏ L ∈ smallIrred z, g L.natDegree
      = ∏ e ∈ Finset.range (z + 1), g e ^ irredCount e := by
  classical
  simp only [smallIrred]
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl (fun e _ => ?_)
    rw [Finset.prod_image]
    · have hconst : ∀ p ∈ (Finset.univ.filter
          (fun p : {p : (ZMod 3)[X] // p.Monic ∧ p.natDegree = e} => Irreducible p.1)),
          g p.1.natDegree = g e := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [p.2.2]
      calc (∏ p ∈ (Finset.univ.filter
            (fun p : {p : (ZMod 3)[X] // p.Monic ∧ p.natDegree = e} => Irreducible p.1)),
            g p.1.natDegree)
          = ∏ p ∈ (Finset.univ.filter
            (fun p : {p : (ZMod 3)[X] // p.Monic ∧ p.natDegree = e} => Irreducible p.1)),
            g e := Finset.prod_congr rfl hconst
        _ = (g e) ^ irredCount e := by
            rw [Finset.prod_const]
            congr 1
    · intro p _ q _ hpq
      exact Subtype.ext hpq
  · intro e _ e' _ hne
    refine Finset.disjoint_left.mpr ?_
    intro L hL hL'
    rw [Finset.mem_image] at hL hL'
    obtain ⟨p, hp, hpL⟩ := hL
    obtain ⟨q, hq, hqL⟩ := hL'
    rw [Finset.mem_filter] at hp hq
    have hval : (p : (ZMod 3)[X]) = (q : (ZMod 3)[X]) := hpL.trans hqL.symm
    apply hne
    calc e = p.1.natDegree := p.2.2.symm
      _ = q.1.natDegree := by rw [hval]
      _ = e' := q.2.2

/-- 去掉次数 `0` 后的次数乘积形式。 -/
theorem prod_smallIrred_Icc (z : ℕ) (g : ℕ → ℚ) :
    ∏ L ∈ smallIrred z, g L.natDegree
      = ∏ e ∈ (Finset.Icc 1 z : Finset ℕ), g e ^ irredCount e := by
  rw [prod_smallIrred]
  have hsplit : Finset.range (z + 1) = insert 0 (Finset.Icc 1 z) := by
    ext e
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.prod_insert (by simp), irredCount_zero, pow_zero, one_mul]

/-- 小因子筛组按次数压缩后的局部乘积。 -/
noncomputable def smallLocalProduct (z : ℕ) : ℚ :=
  ∏ e ∈ Finset.Icc 1 z, localDensityBase e ^ irredCount e

lemma smallLocalProduct_nonneg (z : ℕ) : 0 ≤ smallLocalProduct z := by
  unfold smallLocalProduct
  apply Finset.prod_nonneg
  intro e he
  rw [Finset.mem_Icc] at he
  exact pow_nonneg (le_of_lt (localDensityBase_pos he.1)) _

lemma irredCount_one_le : irredCount 1 ≤ 3 := by
  have h := irredCount_mul_le 1
  norm_num at h ⊢
  exact h

lemma irredCount_two_le : irredCount 2 ≤ 4 := by
  have h := irredCount_mul_le 2
  norm_num at h ⊢
  omega

lemma localDensityBase_one : localDensityBase 1 = 1 / 3 := by
  norm_num [localDensityBase]

lemma localDensityBase_two : localDensityBase 2 = 7 / 9 := by
  norm_num [localDensityBase]

lemma smallLocalProduct_base : (1 / 3 : ℚ) ^ 8 ≤ smallLocalProduct 2 := by
  have hQ : smallLocalProduct 2 =
      localDensityBase 1 ^ irredCount 1 * localDensityBase 2 ^ irredCount 2 := by
    unfold smallLocalProduct
    rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} from by decide]
    simp
  rw [hQ]
  have h1 : (1 / 3 : ℚ) ^ 3 ≤ localDensityBase 1 ^ irredCount 1 := by
    rw [localDensityBase_one]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) irredCount_one_le
  have h2 : (1 / 3 : ℚ) ^ 4 ≤ localDensityBase 2 ^ irredCount 2 := by
    have hbase : (1 / 3 : ℚ) ≤ localDensityBase 2 := by
      rw [localDensityBase_two]
      norm_num
    have hbase0 : (0 : ℚ) ≤ 1 / 3 := by norm_num
    have hpow : (1 / 3 : ℚ) ^ 4 ≤ localDensityBase 2 ^ 4 :=
      pow_le_pow_left₀ hbase0 hbase 4
    have hrho1 : localDensityBase 2 ≤ 1 := by
      rw [localDensityBase_two]
      norm_num
    have hpow2 : localDensityBase 2 ^ 4 ≤ localDensityBase 2 ^ irredCount 2 :=
      pow_le_pow_of_le_one
        (le_of_lt (localDensityBase_pos (by norm_num : 1 ≤ 2))) hrho1 irredCount_two_le
    exact hpow.trans hpow2
  have h7 : (1 / 3 : ℚ) ^ 7 ≤
      localDensityBase 1 ^ irredCount 1 * localDensityBase 2 ^ irredCount 2 := by
    calc (1 / 3 : ℚ) ^ 7 = (1 / 3) ^ 3 * (1 / 3) ^ 4 := by ring
      _ ≤ localDensityBase 1 ^ irredCount 1 * localDensityBase 2 ^ irredCount 2 :=
          mul_le_mul h1 h2 (by norm_num)
            (pow_nonneg (by rw [localDensityBase_one]; norm_num) _)
  have h87 : (1 / 3 : ℚ) ^ 8 ≤ (1 / 3) ^ 7 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num : 7 ≤ 8)
  exact h87.trans h7

/-- 压缩乘积的下界（`z ≥ 2`）。 -/
lemma smallLocalProduct_lower (z : ℕ) (hz : 2 ≤ z) :
    (1 / 3 : ℚ) ^ 8 * (∏ e ∈ (Finset.Icc 3 z : Finset ℕ), (1 - 2 / (e : ℚ)))
      ≤ smallLocalProduct z := by
  induction z, hz using Nat.le_induction with
  | base =>
      have hempty : (∏ e ∈ (Finset.Icc 3 2 : Finset ℕ), (1 - 2 / (e : ℚ))) = 1 := by
        rw [show (Finset.Icc 3 2 : Finset ℕ) = ∅ from by decide]
        simp
      rw [hempty, mul_one]
      exact smallLocalProduct_base
  | succ n hn ih =>
      have hQstep : smallLocalProduct (n + 1) =
          smallLocalProduct n * localDensityBase (n + 1) ^ irredCount (n + 1) := by
        unfold smallLocalProduct
        rw [Finset.prod_Icc_succ_top (by omega)]
      have hPstep : (∏ e ∈ (Finset.Icc 3 (n + 1) : Finset ℕ), (1 - 2 / (e : ℚ)))
          = (∏ e ∈ (Finset.Icc 3 n : Finset ℕ), (1 - 2 / (e : ℚ))) *
              (1 - 2 / ((n : ℚ) + 1)) := by
        rw [Finset.prod_Icc_succ_top (by omega)]
        push_cast
        ring_nf
      rw [hQstep, hPstep]
      have hfac : 1 - 2 / ((n : ℚ) + 1) ≤
          localDensityBase (n + 1) ^ irredCount (n + 1) := by
        have h := localDensityBase_pow_ge (e := n + 1) (by omega : 3 ≤ n + 1)
        simpa using h
      have hb0 : (0 : ℚ) ≤ 1 - 2 / ((n : ℚ) + 1) := by
        have hle : (2 : ℚ) / ((n : ℚ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast (by omega : 2 ≤ n + 1)
        linarith
      calc (1 / 3 : ℚ) ^ 8 *
              ((∏ e ∈ (Finset.Icc 3 n : Finset ℕ), (1 - 2 / (e : ℚ))) *
                (1 - 2 / ((n : ℚ) + 1)))
          = ((1 / 3 : ℚ) ^ 8 *
              (∏ e ∈ (Finset.Icc 3 n : Finset ℕ), (1 - 2 / (e : ℚ)))) *
                (1 - 2 / ((n : ℚ) + 1)) := by ring
        _ ≤ smallLocalProduct n * localDensityBase (n + 1) ^ irredCount (n + 1) :=
            mul_le_mul ih hfac hb0 (smallLocalProduct_nonneg n)

/-- 望远镜乘积：`∏_{e=3}^{z} (1 - 2/e) = 2/(z(z-1))`。 -/
lemma prod_Icc_one_sub_two_div (z : ℕ) (hz : 3 ≤ z) :
    (∏ e ∈ (Finset.Icc 3 z : Finset ℕ), (1 - 2 / (e : ℚ))) = 2 / (z * (z - 1)) := by
  induction z, hz using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih]
      have hn0 : (n : ℚ) ≠ 0 := by
        have : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
        exact ne_of_gt this
      have hn1 : ((n : ℚ) - 1) ≠ 0 := by
        have hn_gt : (1 : ℚ) < n := by exact_mod_cast (by omega : 1 < n)
        linarith
      have hn2 : ((n : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hn0, hn1, hn2]
      ring

/-- 压缩乘积的最终显式下界：`1/(10^6 (z+1)^2)`。 -/
lemma smallLocalProduct_lower_final (z : ℕ) :
    (1 / (10 ^ 6 * ((z : ℚ) + 1) ^ 2)) ≤ smallLocalProduct z := by
  by_cases h0 : z = 0
  · subst z
    have hQ : smallLocalProduct 0 = 1 := by
      unfold smallLocalProduct
      rw [show (Finset.Icc 1 0 : Finset ℕ) = ∅ from by decide]
      simp
    rw [hQ]
    norm_num
  by_cases h1 : z = 1
  · subst z
    have hQ : smallLocalProduct 1 = localDensityBase 1 ^ irredCount 1 := by
      unfold smallLocalProduct
      rw [show (Finset.Icc 1 1 : Finset ℕ) = {1} from by decide]
      simp
    rw [hQ, localDensityBase_one]
    have h1' : (1 / 3 : ℚ) ^ 3 ≤ (1 / 3) ^ irredCount 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) irredCount_one_le
    have hconst : (1 : ℚ) / (10 ^ 6 * (((1 : ℕ) : ℚ) + 1) ^ 2) ≤ (1 / 3) ^ 3 := by
      norm_num
    exact hconst.trans h1'
  by_cases h2 : z = 2
  · subst z
    have hconst : (1 : ℚ) / (10 ^ 6 * (((2 : ℕ) : ℚ) + 1) ^ 2) ≤ (1 / 3) ^ 8 := by
      norm_num
    exact hconst.trans smallLocalProduct_base
  have hz3 : 3 ≤ z := by omega
  have hmain := smallLocalProduct_lower z (by omega)
  have htel : (∏ e ∈ (Finset.Icc 3 z : Finset ℕ), (1 - 2 / (e : ℚ)))
      = 2 / ((z : ℚ) * ((z : ℚ) - 1)) := by
    rw [prod_Icc_one_sub_two_div z hz3]
  rw [htel] at hmain
  have hgoal : (1 : ℚ) / (10 ^ 6 * ((z : ℚ) + 1) ^ 2)
      ≤ (1 / 3 : ℚ) ^ 8 * (2 / ((z : ℚ) * ((z : ℚ) - 1))) := by
    have hz3q : (3 : ℚ) ≤ z := by exact_mod_cast hz3
    have hpos1 : (0 : ℚ) < (z : ℚ) := by linarith
    have hpos2 : (0 : ℚ) < (z : ℚ) - 1 := by linarith
    field_simp
    nlinarith
  exact hgoal.trans hmain

/-- 自然数乘积到有理数乘积的换算。 -/
theorem prod_nat_sub_cast {α : Type*} (s : Finset α) (e c : α → ℕ)
    (hc : ∀ a ∈ s, c a ≤ 3 ^ e a) :
    ((∏ a ∈ s, (3 ^ e a - c a) : ℕ) : ℚ)
      = (3 : ℚ) ^ (∑ a ∈ s, e a) *
          ∏ a ∈ s, (1 - (c a : ℚ) / 3 ^ (e a)) := by
  classical
  rw [Nat.cast_prod]
  have hfac : ∀ a ∈ s, ((3 ^ e a - c a : ℕ) : ℚ) =
      (3 : ℚ) ^ (e a) * (1 - (c a : ℚ) / 3 ^ (e a)) := by
    intro a ha
    rw [Nat.cast_sub (hc a ha)]
    push_cast
    have h3 : (3 : ℚ) ^ (e a) ≠ 0 := by positivity
    field_simp
  calc (∏ a ∈ s, ((3 ^ e a - c a : ℕ) : ℚ))
      = ∏ a ∈ s, ((3 : ℚ) ^ (e a) * (1 - (c a : ℚ) / 3 ^ (e a))) :=
        Finset.prod_congr rfl hfac
    _ = (∏ a ∈ s, (3 : ℚ) ^ (e a)) *
        ∏ a ∈ s, (1 - (c a : ℚ) / 3 ^ (e a)) := Finset.prod_mul_distrib
    _ = (3 : ℚ) ^ (∑ a ∈ s, e a) *
        ∏ a ∈ s, (1 - (c a : ℚ) / 3 ^ (e a)) := by
        rw [Finset.prod_pow_eq_pow_sum]

/-- 小因子截断筛的显式正下界：候选数至少为 `3^(3h-1)/(10^6 (z+1)^2)`。 -/
theorem card_good_smallIrred_lower {H : (ZMod 3)[X]} {h z : ℕ} (hh : 1 ≤ h)
    (hbound : (∑ L ∈ smallIrred z, L.natDegree) ≤ h) :
    (1 / (10 ^ 6 * ((z : ℚ) + 1) ^ 2)) * (3 : ℚ) ^ (3 * h - 1)
      ≤ (Nat.card {p : CubeTriple h // ∀ L ∈ smallIrred z,
          ¬ L ∣ cubeTriplePoly p ∧ ¬ L ∣ H ^ 3 - cubeTriplePoly p} : ℚ) := by
  classical
  set d : ℕ := ∑ L ∈ smallIrred z, L.natDegree with hd
  set Pnat : ℕ := ∏ L ∈ smallIrred z,
    (3 ^ L.natDegree - (if L ∣ H ^ 3 then 1 else 2)) with hPnat
  have hc : ∀ L ∈ smallIrred z, (if L ∣ H ^ 3 then 1 else 2) ≤ 3 ^ L.natDegree := by
    intro L hL
    have hirr := (mem_smallIrred.mp hL).2.1
    have hpos : 0 < L.natDegree := hirr.natDegree_pos
    have h3 : 3 ≤ 3 ^ L.natDegree := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ L.natDegree := Nat.pow_le_pow_right (by norm_num) hpos
    have hien : (if L ∣ H ^ 3 then 1 else 2) ≤ 2 := by
      by_cases h : L ∣ H ^ 3 <;> simp [h]
    omega
  have hcast : (Nat.card {p : CubeTriple h // ∀ L ∈ smallIrred z,
        ¬ L ∣ cubeTriplePoly p ∧ ¬ L ∣ H ^ 3 - cubeTriplePoly p} : ℚ)
      = (3 : ℚ) ^ (3 * h - 1 - d) * (Pnat : ℚ) := by
    rw [card_good_smallIrred_eq hh hbound, hd, hPnat]
    push_cast
    ring
  have hP : (Pnat : ℚ) = (3 : ℚ) ^ d *
      ∏ L ∈ smallIrred z,
        (1 - (if L ∣ H ^ 3 then (1 : ℚ) else 2) / 3 ^ L.natDegree) := by
    rw [hPnat, hd]
    simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_ofNat] using
      (prod_nat_sub_cast (smallIrred z) (fun L => L.natDegree)
        (fun L => if L ∣ H ^ 3 then 1 else 2) hc)
  have hle_local : (∏ L ∈ smallIrred z, localDensityBase L.natDegree) ≤
      ∏ L ∈ smallIrred z,
        (1 - (if L ∣ H ^ 3 then (1 : ℚ) else 2) / 3 ^ L.natDegree) := by
    refine Finset.prod_le_prod₀ (fun L hL => ?_) (fun L hL => ?_)
    · exact le_of_lt (localDensityBase_pos (mem_smallIrred.mp hL).2.1.natDegree_pos)
    · have h3 : (0 : ℚ) < 3 ^ L.natDegree := by positivity
      have hcL : (if L ∣ H ^ 3 then (1 : ℚ) else 2) ≤ 2 := by
        by_cases h : L ∣ H ^ 3 <;> simp [h]
      have hdiv : (if L ∣ H ^ 3 then (1 : ℚ) else 2) / 3 ^ L.natDegree ≤
          2 / 3 ^ L.natDegree := by
        exact div_le_div_of_nonneg_right hcL (le_of_lt h3)
      have := sub_le_sub_left hdiv 1
      simpa [localDensityBase] using this
  have hbase : (∏ L ∈ smallIrred z, localDensityBase L.natDegree) =
      smallLocalProduct z := by
    rw [prod_smallIrred_Icc z localDensityBase]
    rfl
  have hQ : 1 / (10 ^ 6 * ((z : ℚ) + 1) ^ 2) ≤
      ∏ L ∈ smallIrred z, localDensityBase L.natDegree := by
    rw [hbase]
    exact smallLocalProduct_lower_final z
  have hPlocal : 1 / (10 ^ 6 * ((z : ℚ) + 1) ^ 2) ≤
      ∏ L ∈ smallIrred z,
        (1 - (if L ∣ H ^ 3 then (1 : ℚ) else 2) / 3 ^ L.natDegree) :=
    hQ.trans hle_local
  calc (1 / (10 ^ 6 * ((z : ℚ) + 1) ^ 2)) * (3 : ℚ) ^ (3 * h - 1)
      = (3 : ℚ) ^ (3 * h - 1) * (1 / (10 ^ 6 * ((z : ℚ) + 1) ^ 2)) := by ring
    _ ≤ (3 : ℚ) ^ (3 * h - 1) *
          ∏ L ∈ smallIrred z,
            (1 - (if L ∣ H ^ 3 then (1 : ℚ) else 2) / 3 ^ L.natDegree) :=
        mul_le_mul_of_nonneg_left hPlocal (by positivity)
    _ = (3 : ℚ) ^ (3 * h - 1 - d) * ((3 : ℚ) ^ d *
          ∏ L ∈ smallIrred z,
            (1 - (if L ∣ H ^ 3 then (1 : ℚ) else 2) / 3 ^ L.natDegree)) := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega
    _ = (3 : ℚ) ^ (3 * h - 1 - d) * (Pnat : ℚ) := by rw [hP]
    _ = (Nat.card {p : CubeTriple h // ∀ L ∈ smallIrred z,
          ¬ L ∣ cubeTriplePoly p ∧ ¬ L ∣ H ^ 3 - cubeTriplePoly p} : ℚ) := hcast.symm

-- 公理审计
#print axioms prod_smallIrred
#print axioms prod_smallIrred_Icc
#print axioms irredCount_zero
#print axioms localDensityBase_pos
#print axioms localDensityBase_pow_ge
#print axioms smallLocalProduct_lower
#print axioms prod_Icc_one_sub_two_div
#print axioms smallLocalProduct_lower_final
#print axioms prod_nat_sub_cast
#print axioms card_good_smallIrred_lower

end FormalDerivativeParity
