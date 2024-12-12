import FormalDerivativeParity.Sieve.SelbergMainTerm
import Mathlib.Tactic

/-!
# 差对筛的误差项与统一上界

对固定 `h`、窗口 `{n | A ≤ n ≤ B}` 与筛层 `z`，本模块证明

    siftedSum ≤ (B - A + 1) / G + 2 z^12,

其中 `G = Σ_{d | P(z), d ≤ z} g(d)` 是显式的有限和。误差项只用最粗的估计：

* 权 `|w_d| ≤ d ≤ z²`（非零项要求 `d ≤ z`，故 `d > z²` 时 `Λ²` 权为零）；
* `|Λ²(d)| ≤ z^8`（不超过 `d² ≤ z^4` 个非零对，每对 `≤ z^4`）；
* 余项 `|R_d| ≤ ρ_h(d) ≤ d ≤ z²`；
* 非零项个数 `≤ z² + 1`。

取 `z = ⌊X^{1/24}⌋` 时 `z^12 ≈ X^{1/2}`，主项是 `≍ X / G`，误差被吸收。
把 `G` 换成 `≫ (log z)² / S(h)` 的解析下界（Mertens 型 Euler 乘积估计）是
后续模块的事。
-/

namespace FormalDerivativeParity

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

set_option linter.style.haveILetI false

/-- `ℕ` 上的乘积单调性（避免依赖 `MulLeftMono` 实例）。 -/
theorem prod_le_prod_nat {s : Finset ℕ} {f g : ℕ → ℕ} (h : ∀ p ∈ s, f p ≤ g p) :
    (∏ p ∈ s, f p) ≤ ∏ p ∈ s, g p := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))

theorem abs_selbergY_eq (h A B z : ℕ) (hz : 1 ≤ z) {e : ℕ} (he : e ∈ selbergIdx z) :
    |selbergY h A B z e| = (diffSieve h A B z).selbergTerms e / selbergG h A B z := by
  rw [selbergY_eq he, abs_div, abs_mul]
  have hg : 0 < (diffSieve h A B z).selbergTerms e :=
    BoundingSieve.selbergTerms_pos (mem_selbergIdx.mp he).1
  have hG : 0 < selbergG h A B z := selbergG_pos hz
  have hmu : |(ArithmeticFunction.moebius e : ℝ)| = 1 := by
    have hsf : Squarefree e :=
      Squarefree.squarefree_of_dvd (mem_selbergIdx.mp he).1 (sieveModulus_squarefree z)
    have h := ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsf
    exact_mod_cast h
  rw [hmu, one_mul, abs_of_pos hg, abs_of_pos hG]

/-- `Σ |y_e| = 1`。 -/
theorem sum_abs_selbergY (h A B z : ℕ) (hz : 1 ≤ z) :
    (∑ e ∈ selbergIdx z, |selbergY h A B z e|) = 1 := by
  have hG := selbergG_pos (h := h) (A := A) (B := B) hz
  have hGne : selbergG h A B z ≠ 0 := hG.ne'
  rw [Finset.sum_congr rfl (fun e he => abs_selbergY_eq h A B z hz he), ← Finset.sum_div,
    selbergG]
  exact div_self hGne

/-- `d > z` 时权为零。 -/
theorem selbergW_eq_zero_of_gt (h A B z : ℕ) {d : ℕ} (hd : z < d) :
    selbergW h A B z d = 0 := by
  rw [selbergW]
  have hempty : (selbergIdx z).filter (fun e => d ∣ e) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro e he hde
    have hP : e ∣ sieveModulus z := (mem_selbergIdx.mp he).1
    have he0 : 0 < e := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (sieveModulus_ne_zero z) hP)
    have h1 : d ≤ e := Nat.le_of_dvd he0 hde
    have h2 : e ≤ z := (mem_selbergIdx.mp he).2
    omega
  rw [hempty, Finset.sum_empty, mul_zero]

/-- 权上界：`|w_d| ≤ d`。 -/
theorem abs_selbergW_le (h A B z : ℕ) (hz : 1 ≤ z) (d : ℕ) : |selbergW h A B z d| ≤ (d : ℝ) := by
  classical
  by_cases hdP : d ∣ sieveModulus z
  · have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (sieveModulus_ne_zero z) hdP
    have hnu : 0 < (diffSieve h A B z).nu d := BoundingSieve.nu_pos_of_dvd_prodPrimes hdP
    have hnuR : (0 : ℝ) < ((diffSieve h A B z).nu d)⁻¹ := by positivity
    rw [selbergW, abs_mul, abs_of_pos hnuR]
    have h1 : |∑ e ∈ (selbergIdx z).filter (fun e => d ∣ e),
        (ArithmeticFunction.moebius (e / d) : ℝ) * selbergY h A B z e| ≤ 1 := by
      calc |∑ e ∈ (selbergIdx z).filter (fun e => d ∣ e),
            (ArithmeticFunction.moebius (e / d) : ℝ) * selbergY h A B z e|
          ≤ ∑ e ∈ (selbergIdx z).filter (fun e => d ∣ e),
              |(ArithmeticFunction.moebius (e / d) : ℝ) * selbergY h A B z e| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ (selbergIdx z).filter (fun e => d ∣ e), |selbergY h A B z e| := by
            refine Finset.sum_le_sum (fun e _ => ?_)
            rw [abs_mul]
            have hmu : |(ArithmeticFunction.moebius (e / d) : ℝ)| ≤ 1 := by
              have h := ArithmeticFunction.abs_moebius_le_one (n := e / d)
              exact_mod_cast h
            nlinarith [abs_nonneg (selbergY h A B z e)]
        _ ≤ ∑ e ∈ selbergIdx z, |selbergY h A B z e| := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro e _ _
            exact abs_nonneg _
        _ = 1 := sum_abs_selbergY h A B z hz
    calc ((diffSieve h A B z).nu d)⁻¹
          * |∑ e ∈ (selbergIdx z).filter (fun e => d ∣ e),
              (ArithmeticFunction.moebius (e / d) : ℝ) * selbergY h A B z e|
        ≤ ((diffSieve h A B z).nu d)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 hnuR.le
      _ = (d : ℝ) / (pairRho h d : ℝ) := by
          have hnu_eq : (diffSieve h A B z).nu d = (pairRho h d : ℝ) / (d : ℝ) :=
            pairNu_eq_div hd0 (Squarefree.squarefree_of_dvd hdP (sieveModulus_squarefree z))
          rw [hnu_eq, inv_div, mul_one]
      _ ≤ (d : ℝ) := by
          have h1 : (1 : ℝ) ≤ (pairRho h d : ℝ) := by
            exact_mod_cast pairRho_pos h d
          calc (d : ℝ) / (pairRho h d : ℝ) ≤ (d : ℝ) / 1 := by gcongr
            _ = (d : ℝ) := by ring
  · have hempty : (selbergIdx z).filter (fun e => d ∣ e) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro e he hde
      exact hdP (hde.trans (mem_selbergIdx.mp he).1)
    rw [selbergW, hempty, Finset.sum_empty, mul_zero, abs_zero]
    exact Nat.cast_nonneg d

/-- `Λ²` 权在 `d > z²` 上为零。 -/
theorem lambdaSquared_eq_zero_of_gt (h A B z : ℕ) {d : ℕ} (hd : z ^ 2 < d) :
    BoundingSieve.lambdaSquared (selbergW h A B z) d = 0 := by
  rw [BoundingSieve.lambdaSquared]
  refine Finset.sum_eq_zero (fun d1 _ => Finset.sum_eq_zero (fun d2 _ => ?_))
  by_cases h1 : selbergW h A B z d1 = 0
  · split_ifs with _hl
    · rw [h1, zero_mul]
    · rfl
  · by_cases h2 : selbergW h A B z d2 = 0
    · split_ifs with _hl
      · rw [h2, mul_zero]
      · rfl
    · have hz1 : d1 ≤ z := by
        by_contra hlt
        exact h1 (selbergW_eq_zero_of_gt h A B z (Nat.lt_of_not_le hlt))
      have hz2 : d2 ≤ z := by
        by_contra hlt
        exact h2 (selbergW_eq_zero_of_gt h A B z (Nat.lt_of_not_le hlt))
      have hlcm : Nat.lcm d1 d2 ≤ d1 * d2 := by
        rcases Nat.eq_zero_or_pos (d1 * d2) with h0 | h0
        · rcases (Nat.mul_eq_zero.mp h0) with h' | h'
          · rw [h']
            simp
          · rw [h']
            simp
        · exact Nat.le_of_dvd h0 (Nat.lcm_dvd (dvd_mul_right d1 d2) (dvd_mul_left d2 d1))
      have hmul : d1 * d2 ≤ z ^ 2 := by
        calc d1 * d2 ≤ z * z := Nat.mul_le_mul hz1 hz2
          _ = z ^ 2 := by ring
      have : Nat.lcm d1 d2 < d := by omega
      rw [if_neg (by omega : ¬(d = Nat.lcm d1 d2))]

/-- 除数个数不超过 `d`。 -/
theorem card_divisors_le (d : ℕ) : d.divisors.card ≤ d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hsub : d.divisors ⊆ Finset.Icc 1 d := by
      intro x hx
      obtain ⟨hxd, -⟩ := Nat.mem_divisors.mp hx
      exact Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd hxd),
          Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hxd⟩
    calc d.divisors.card ≤ (Finset.Icc 1 d).card := Finset.card_le_card hsub
      _ = d := by rw [Nat.card_Icc]; omega

/-- `|Λ²(d)| ≤ z^8`（对 `d ≤ z²`）。 -/
theorem abs_lambdaSquared_le (h A B z : ℕ) (hz : 1 ≤ z) {d : ℕ} (hd : d ≤ z ^ 2) :
    |BoundingSieve.lambdaSquared (selbergW h A B z) d| ≤ (z : ℝ) ^ 8 := by
  classical
  have hwd : ∀ d1 ∈ d.divisors, |selbergW h A B z d1| ≤ (z : ℝ) ^ 2 := by
    intro d1 hd1
    obtain ⟨hdvd, hd0⟩ := Nat.mem_divisors.mp hd1
    have h1 : |selbergW h A B z d1| ≤ (d1 : ℝ) :=
      abs_selbergW_le h A B z hz d1
    have h2 : d1 ≤ z ^ 2 := by
      calc d1 ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd
        _ ≤ z ^ 2 := hd
    calc |selbergW h A B z d1| ≤ (d1 : ℝ) := h1
      _ ≤ (z : ℝ) ^ 2 := by exact_mod_cast h2
  have hcard : ((d.divisors.card : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
    have h1 : d.divisors.card ≤ d := card_divisors_le d
    have h2 : (d : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast hd
    calc ((d.divisors.card : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
      _ ≤ (z : ℝ) ^ 2 := h2
  rw [BoundingSieve.lambdaSquared]
  calc |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
        (if d = Nat.lcm d1 d2 then selbergW h A B z d1 * selbergW h A B z d2 else 0)|
      ≤ ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors,
          (if d = Nat.lcm d1 d2 then selbergW h A B z d1 * selbergW h A B z d2 else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
          |if d = Nat.lcm d1 d2 then selbergW h A B z d1 * selbergW h A B z d2 else 0| := by
        refine Finset.sum_le_sum (fun d1 _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        refine Finset.sum_le_sum (fun d1 hd1 => Finset.sum_le_sum (fun d2 hd2 => ?_))
        have hA := hwd d1 hd1
        have hB := hwd d2 hd2
        by_cases h : d = Nat.lcm d1 d2
        · rw [if_pos h, abs_mul]
          exact mul_le_mul hA hB (abs_nonneg _) (by positivity)
        · rw [if_neg h, abs_zero]
          positivity
    _ = ((d.divisors.card : ℕ) : ℝ) * ((d.divisors.card : ℕ) : ℝ)
          * ((z : ℝ) ^ 2 * (z : ℝ) ^ 2) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 * ((z : ℝ) ^ 2 * (z : ℝ) ^ 2) := by
        have h0 : (0 : ℝ) ≤ ((d.divisors.card : ℕ) : ℝ) := Nat.cast_nonneg _
        have h1 : ((d.divisors.card : ℕ) : ℝ) * ((d.divisors.card : ℕ) : ℝ)
            ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := mul_le_mul hcard hcard h0 (by positivity)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (z : ℝ) ^ 8 := by ring

/-- 平方自由 `d` 的根类个数不超过 `d`。 -/
theorem pairRho_le_self {h d : ℕ} (hsf : Squarefree d) : pairRho h d ≤ d := by
  have h1 : pairRho h d ≤ ∏ p ∈ d.primeFactors, p := by
    rw [pairRho]
    refine prod_le_prod_nat (fun p hp => ?_)
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs <;> omega
  rwa [Nat.prod_primeFactors_of_squarefree hsf] at h1

/-- **误差项**：`errSum ≤ 2 z^12`。 -/
theorem errSum_selbergW_le (h A B z : ℕ) (hz : 1 ≤ z) :
    (diffSieve h A B z).errSum (BoundingSieve.lambdaSquared (selbergW h A B z))
      ≤ 2 * (z : ℝ) ^ 12 := by
  classical
  rw [BoundingSieve.errSum,
    show (diffSieve h A B z).prodPrimes = sieveModulus z from rfl]
  have hsum : (∑ d ∈ Nat.divisors (sieveModulus z),
        |BoundingSieve.lambdaSquared (selbergW h A B z) d| * |(diffSieve h A B z).rem d|)
      = ∑ d ∈ (Nat.divisors (sieveModulus z)).filter
          (fun d => BoundingSieve.lambdaSquared (selbergW h A B z) d ≠ 0),
          |BoundingSieve.lambdaSquared (selbergW h A B z) d| * |(diffSieve h A B z).rem d| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    by_cases hzero : BoundingSieve.lambdaSquared (selbergW h A B z) d = 0
    · rw [if_neg (by simp [hzero]), hzero, abs_zero, zero_mul]
    · rw [if_pos (by simp [hzero])]
  rw [hsum]
  set S := (Nat.divisors (sieveModulus z)).filter
    (fun d => BoundingSieve.lambdaSquared (selbergW h A B z) d ≠ 0) with hS
  have hmem : ∀ d ∈ S, d ≤ z ^ 2 ∧ d ∣ sieveModulus z := by
    intro d hd
    rw [hS, Finset.mem_filter] at hd
    refine ⟨?_, (Nat.mem_divisors.mp hd.1).1⟩
    by_contra hgt
    exact hd.2 (lambdaSquared_eq_zero_of_gt h A B z (by omega))
  have hcard : (S.card : ℝ) ≤ (z : ℝ) ^ 2 + 1 := by
    have hsub : S ⊆ Finset.range (z ^ 2 + 1) := by
      intro d hd
      rw [Finset.mem_range]
      have := (hmem d hd).1
      omega
    calc (S.card : ℝ) ≤ ((Finset.range (z ^ 2 + 1)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (z : ℝ) ^ 2 + 1 := by rw [Finset.card_range]; push_cast; ring
  have hterm : ∀ d ∈ S,
      |BoundingSieve.lambdaSquared (selbergW h A B z) d| * |(diffSieve h A B z).rem d|
        ≤ (z : ℝ) ^ 8 * (z : ℝ) ^ 2 := by
    intro d hd
    obtain ⟨hdz, hdP⟩ := hmem d hd
    have hsf : Squarefree d := Squarefree.squarefree_of_dvd hdP (sieveModulus_squarefree z)
    have h1 : |BoundingSieve.lambdaSquared (selbergW h A B z) d| ≤ (z : ℝ) ^ 8 :=
      abs_lambdaSquared_le h A B z hz hdz
    have h2 : |(diffSieve h A B z).rem d| ≤ (z : ℝ) ^ 2 := by
      refine le_trans (diffSieve_rem_le (h := h) (A := A) (B := B) hdP) ?_
      calc (pairRho h d : ℝ) ≤ (d : ℝ) := by exact_mod_cast pairRho_le_self hsf
        _ ≤ (z : ℝ) ^ 2 := by exact_mod_cast hdz
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  calc (∑ d ∈ S, |BoundingSieve.lambdaSquared (selbergW h A B z) d|
        * |(diffSieve h A B z).rem d|)
      ≤ ∑ d ∈ S, (z : ℝ) ^ 8 * (z : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * ((z : ℝ) ^ 8 * (z : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((z : ℝ) ^ 2 + 1) * ((z : ℝ) ^ 8 * (z : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 2 * (z : ℝ) ^ 2 * ((z : ℝ) ^ 8 * (z : ℝ) ^ 2) := by
        have hz1 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
          have : (1 : ℕ) ≤ z ^ 2 := by nlinarith
          exact_mod_cast this
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
    _ = 2 * (z : ℝ) ^ 12 := by ring

set_option maxHeartbeats 1000000 in
/-- **筛后样本上界**：`siftedSum ≤ (B - A + 1)/G + 2 z^12`。 -/
theorem siftedSum_le (h A B z : ℕ) (hz : 1 ≤ z) :
    (diffSieve h A B z).siftedSum
      ≤ ((B - A + 1 : ℕ) : ℝ) / selbergG h A B z + 2 * (z : ℝ) ^ 12 := by
  classical
  have hw1 : selbergW h A B z 1 = 1 := selbergW_one (h := h) (A := A) (B := B) (z := z) hz
  have hub : BoundingSieve.IsUpperMoebius
      (BoundingSieve.lambdaSquared (selbergW h A B z)) :=
    BoundingSieve.upperMoebius_lambdaSquared (selbergW h A B z) hw1
  have hupper := BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius
    (s := diffSieve h A B z)
    (muPlus := BoundingSieve.lambdaSquared (selbergW h A B z)) hub
  have hmain : BoundingSieve.mainSum (s := diffSieve h A B z)
      (BoundingSieve.lambdaSquared (selbergW h A B z)) = (selbergG h A B z)⁻¹ :=
    mainSum_selbergW (h := h) (A := A) (B := B) (z := z) hz
  have herr : BoundingSieve.errSum (s := diffSieve h A B z)
      (BoundingSieve.lambdaSquared (selbergW h A B z)) ≤ 2 * (z : ℝ) ^ 12 :=
    errSum_selbergW_le h A B z hz
  have htM : (diffSieve h A B z).totalMass = ((B - A + 1 : ℕ) : ℝ) := rfl
  rw [hmain, htM] at hupper
  refine hupper.trans ?_
  rw [div_eq_mul_inv]
  linarith [herr]

end FormalDerivativeParity
