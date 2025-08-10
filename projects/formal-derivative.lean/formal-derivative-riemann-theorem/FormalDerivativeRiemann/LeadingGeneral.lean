import FormalDerivativeRiemann.SplitLead
import FormalDerivativeRiemann.CriticalLineGen
import FormalDerivativeRiemann.TowerGen
import FormalDerivativeRiemann.PowerSumDet
import Mathlib.NumberTheory.LegendreSymbol.Complex

set_option maxHeartbeats 4000000
set_option autoImplicit false

/-!
# 一般首项系数：常域扩张到分裂域

块 B 的最后一步。设 `D ∈ F[X]` 首一、`deg D = d = 2g+1`，并设 `K/F` 是有限常域扩张
（`#K = q^N`），`D` 在 `K` 上分裂为互异线性因子 `∏(X − a_i)`，则

`‖AQ (chiResC D) (d−1)‖ = q^g`。

证明是“幂和决定 L 多项式”：

* `PowerSumDet.eq_of_mul_P_eq` 说明 `L·P = m·L − uL′` 且常数项为 `1` 的幂级数唯一；
* 扩张域上的 `L_K` 与基域上的 `∏_α (1 − α^N u)` 有相同的幂和
  （塔对齐 `BQ_tower_eq_gen` + Newton 恒等式 `sum_pow_roots`）；
* 比较 `u^{2g}` 的系数得 `(A_{2g})^N = A^{(K)}_{2g}`，而后者由分裂情形
  `SplitLead.AQ_split_abs` 等于 `(#K)^g`；
* 两边开 `N` 次方即得 `|A_{2g}| = q^g`。

* `exists_addChar_ne_one`：有限域上存在非平凡加法特征（供 `AQ_split_abs` 使用）；
* `coeff_top_Lprod_gen`：`∏(1 − α u)` 的首项系数（允许某些 `α = 0`）；
* `Pser_map_pow_eq_Pser_roots`：扩张域与基域幂和对齐；
* `AQ_abs_of_split_extension`：主结果。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset PowerSeries
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p m : ℕ} [Fact p.Prime] [CharP F p]

/-! ## 非平凡加法特征 -/

/-- **有限域上存在非平凡加法特征**（取值 `ℂ`）。 -/
theorem exists_addChar_ne_one (K : Type*) [Field K] [Finite K] :
    ∃ ψ : AddChar K ℂ, ψ ≠ 1 := by
  refine ⟨AddChar.FiniteField.primitiveChar_to_Complex K, ?_⟩
  intro h1
  have h := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K (a := 1) one_ne_zero
  rw [h1] at h
  exact h (by ext x; simp [AddChar.mulShift_apply])

/-! ## 首项系数（允许零根） -/

theorem Lprod_cons_zero (t : Multiset ℂ) : Lprod (0 ::ₘ t) = Lprod t := by
  simp [Lprod]

theorem natDegree_one_sub_C_mul_X_le (a : ℂ) :
    (1 - Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_one_sub_C_mul_X, if_neg (by omega), if_neg (by omega)]

/-- `∏_{α ∈ s}(1 − α X)` 的次数不超过 `s.card`。 -/
theorem natDegree_LprodP_le (s : Multiset ℂ) : (LprodP s).natDegree ≤ s.card := by
  induction s using Multiset.induction with
  | empty => rw [LprodP_zero]; simp
  | cons a t ih =>
    rw [LprodP_cons, Multiset.card_cons]
    calc ((1 - Polynomial.C a * Polynomial.X) * LprodP t).natDegree
        ≤ (1 - Polynomial.C a * Polynomial.X).natDegree + (LprodP t).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + t.card := Nat.add_le_add (natDegree_one_sub_C_mul_X_le a) ih
      _ = t.card + 1 := by omega

/-- **首项系数（允许某些 `α = 0`）**：`[u^{card s}] ∏(1 − α u) = ∏(−α)`。 -/
theorem coeff_top_Lprod_gen (s : Multiset ℂ) :
    PowerSeries.coeff s.card (Lprod s) = (s.map fun a => -a).prod := by
  by_cases h : ∀ a ∈ s, a ≠ 0
  · exact coeff_top_Lprod h
  · push_neg at h
    obtain ⟨a, ha, ha0⟩ := h
    subst ha0
    have hs : s = 0 ::ₘ s.erase 0 := (Multiset.cons_erase ha).symm
    have hdeg : (LprodP (s.erase 0)).natDegree ≤ (s.erase 0).card := natDegree_LprodP_le _
    have hlt : (LprodP (s.erase 0)).natDegree < (s.erase 0).card + 1 := by omega
    rw [hs, Multiset.map_cons, Multiset.prod_cons, neg_zero, zero_mul, Multiset.card_cons,
      Lprod_cons_zero, ← coe_LprodP, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt

/-- `(∏ α^N) = (∏ α)^N`。 -/
theorem prod_map_pow' (s : Multiset ℂ) (N : ℕ) :
    (s.map fun a => a ^ N).prod = s.prod ^ N := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.prod_cons, mul_pow]

/-! ## `Pser` 的常数项 -/

theorem coeff_zero_Pser (s : Multiset ℂ) : PowerSeries.coeff 0 (Pser s) = (s.card : ℂ) := by
  rw [coeff_Pser]
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    ring

/-! ## 两个对数导数恒等式的对齐 -/

/-- `Lser` 也满足 `L·P = m·L − uL′` 形式（`P` 为逆根幂和）。 -/
theorem Lser_mul_Pser_roots {D : F[X]} {d : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hod : Odd d) (hd1 : 1 ≤ d) :
    Lser D d * Pser (RPoly D d).roots
      = PowerSeries.C ((RPoly D d).roots.card : ℂ) * Lser D d
        - PowerSeries.X * (d⁄dX (Lser D d)) := by
  have hP := Pser_roots_eq hp2 hD hd hod hd1
  have hB := Lser_mul_Bser hp2 hD hd hod
  rw [hP]
  calc Lser D d * (PowerSeries.C ((RPoly D d).roots.card : ℂ) - PowerSeries.X * Bser D)
      = PowerSeries.C ((RPoly D d).roots.card : ℂ) * Lser D d
        - PowerSeries.X * (Lser D d * Bser D) := by ring
    _ = PowerSeries.C ((RPoly D d).roots.card : ℂ) * Lser D d
        - PowerSeries.X * (d⁄dX (Lser D d)) := by rw [hB]

/-- **幂和对齐**：扩张域 `L_K` 与基域上的 `∏_α (1 − α^N u)` 有相同的幂和。 -/
theorem Pser_map_pow_eq_Pser_roots (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra F K] [CharP K p] {N : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card F ^ N)
    (hp2 : p ≠ 2) {D : F[X]} {d : ℕ} (hD : D.Monic) (hd : D.natDegree = d) (hod : Odd d)
    (hd1 : 1 ≤ d) :
    Pser ((RPoly D d).roots.map fun a => a ^ N)
      = Pser (RPoly (D.map (algebraMap F K)) d).roots := by
  ext j
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [coeff_zero_Pser, coeff_zero_Pser, Multiset.card_map, card_roots_RPoly hd1,
      card_roots_RPoly (D := D.map (algebraMap F K)) hd1]
  · haveI : NeZero j := ⟨Nat.pos_iff_ne_zero.mp hj⟩
    rw [coeff_Pser_map_pow, coeff_Pser]
    have hDKmonic : (D.map (algebraMap F K)).Monic := hD.map (algebraMap F K)
    have hDKdeg : (D.map (algebraMap F K)).natDegree = d := by
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap F K) (by
        rw [Polynomial.Monic.leadingCoeff hD]; simp), hd]
    have h1 : ((RPoly D d).roots.map fun a => a ^ (N * j)).sum = -BQ (chiResC D) (N * j) := by
      have h := sum_pow_roots hp2 hD hd hod hd1 (N * j - 1)
      rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N * j)))] at h
    have h2 : ((RPoly (D.map (algebraMap F K)) d).roots.map fun a => a ^ j).sum
        = -BQ (chiResC (D.map (algebraMap F K))) j := by
      have h := sum_pow_roots hp2 hDKmonic hDKdeg hod hd1 (j - 1)
      rwa [Nat.sub_add_cancel hj] at h
    rw [h1, h2, BQ_tower_eq_gen K hcardK (by rw [ringChar.eq F p]; exact hp2) j]

/-! ## 主结果 -/

/-- **一般首项系数（分裂证书形式）**：若 `D` 在常域扩张 `K`（`#K = q^N`）上分裂为
互异线性因子，则 `‖A_{2g}‖ = q^g`。 -/
theorem AQ_abs_of_split_extension (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra F K] [CharP K p] {N : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card F ^ N)
    {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic) (hd : D.natDegree = d)
    (hdg : d = 2 * g + 1) (hg : 1 ≤ g)
    {a : Fin d → K} (ha : Function.Injective a)
    (hDmap : D.map (algebraMap F K) = ∏ i, (Polynomial.X - Polynomial.C (a i))) :
    ‖AQ (chiResC D) (d - 1)‖ = (Fintype.card F : ℝ) ^ g := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hod : Odd d := ⟨g, by omega⟩
  set DK : K[X] := D.map (algebraMap F K) with hDK
  have hDKmonic : DK.Monic := hD.map (algebraMap F K)
  have hDKdeg : DK.natDegree = d := by
    rw [hDK, Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap F K) (by
      rw [Polynomial.Monic.leadingCoeff hD]; simp)]
    exact hd
  -- 幂和一致
  set sN : Multiset ℂ := (RPoly D d).roots.map fun a => a ^ N with hsN
  have hsNcard : sN.card = d - 1 := by rw [hsN, Multiset.card_map, card_roots_RPoly hd1]
  have hP : Pser sN = Pser (RPoly DK d).roots :=
    Pser_map_pow_eq_Pser_roots K hcardK hp2 hD hd hod hd1
  have hid₁ : Lprod sN * Pser sN
      = PowerSeries.C (sN.card : ℂ) * Lprod sN
        - PowerSeries.X * (d⁄dX (Lprod sN)) :=
    Lprod_mul_Pser sN
  have hid₂ : Lser DK d * Pser sN
      = PowerSeries.C (sN.card : ℂ) * Lser DK d
        - PowerSeries.X * (d⁄dX (Lser DK d)) := by
    rw [hP, hsN, Multiset.card_map, card_roots_RPoly hd1,
      ← card_roots_RPoly (D := DK) hd1]
    exact Lser_mul_Pser_roots hp2 hDKmonic hDKdeg hod hd1
  have h0₁ : PowerSeries.coeff 0 (Lprod sN) = 1 := coeff_zero_Lprod _
  have h0₂ : PowerSeries.coeff 0 (Lser DK d) = 1 := by
    rw [Lser, Polynomial.coeff_coe, coeff_LPoly, if_pos (by omega), AQ_zero_gen (chiResC_one DK)]
  have hp0 : PowerSeries.coeff 0 (Pser sN) = (sN.card : ℂ) := coeff_zero_Pser _
  have hLN : Lprod sN = Lser DK d := eq_of_mul_P_eq h0₁ h0₂ hp0 hid₁ hid₂
  -- 比较 `u^{2g}` 的系数
  have hcoef : (sN.map fun a => -a).prod = AQ (chiResC DK) (d - 1) := by
    have h := congrArg (PowerSeries.coeff sN.card) hLN
    rw [coeff_top_Lprod_gen, hsNcard, coeff_Lser hp2 hDKmonic hDKdeg hod] at h
    exact h
  -- 首项系数是 `(∏ α)^N`
  have hsign : ((-1 : ℂ) ^ sN.card) = 1 := by
    rw [hsNcard, show d - 1 = 2 * g from by omega]
    exact Even.neg_one_pow ⟨g, by ring⟩
  have htop : (sN.map fun a => -a).prod = (AQ (chiResC D) (d - 1)) ^ N := by
    rw [Multiset.prod_map_neg, hsign, one_mul, hsN, prod_map_pow', roots_prod_eq hd1,
      show d - 1 = 2 * g from by omega, Even.neg_one_pow ⟨g, by ring⟩, one_mul]
  have hpow : (AQ (chiResC D) (d - 1)) ^ N = AQ (chiResC DK) (d - 1) := by
    rw [← htop, hcoef]
  -- 分裂情形：`|A^{(K)}_{2g}| = (#K)^g`
  obtain ⟨ψ, hψ⟩ := exists_addChar_ne_one K
  have hsplit : ‖AQ (chiResC DK) (d - 1)‖ = (Fintype.card K : ℝ) ^ g := by
    have hkK : ringChar K ≠ 2 := by
      rw [← Algebra.ringChar_eq F K, ringChar.eq F p]
      exact hp2
    rw [hDmap]
    exact AQ_split_abs hdg ha hψ hkK
  -- 取模长并开 `N` 次方
  have hKreal : (Fintype.card K : ℝ) = (Fintype.card F : ℝ) ^ N := by
    rw [hcardK, Nat.cast_pow]
  have hnorm : ‖AQ (chiResC D) (d - 1)‖ ^ N = ((Fintype.card F : ℝ) ^ g) ^ N := by
    rw [← norm_pow, hpow, hsplit, hKreal, ← pow_mul, ← pow_mul, Nat.mul_comm g N]
  have hN : N ≠ 0 := NeZero.ne N
  refine le_antisymm ?_ ?_
  · rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hN, hnorm]
  · rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) hN, hnorm]

end FormalDerivativeRiemann

