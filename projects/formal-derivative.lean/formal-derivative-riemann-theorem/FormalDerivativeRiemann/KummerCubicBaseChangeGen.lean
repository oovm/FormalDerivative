import FormalDerivativeRiemann.KummerSplitLeadGen
import FormalDerivativeRiemann.KummerSplitLeadCubicAllD
import FormalDerivativeRiemann.KummerQuarticBaseChange

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# 任意次数 `d ≡ 1 (mod 3)` 的基变换下降（逻辑块 S16）

把 S7c-2（`d = 4` 的 `norm_AQ_three_of_base_change_quartic`）推广到任意次数：

设 `D` 首一、`natDegree = d ≡ 1 (mod 3)`、在常域扩张 `K`（`#K = q^N`）上分裂
为互异线性因子。则 `‖A_{d−1}‖ = q^{(d−1)/2}`。

* `sum_degreeLT_resultant_eq_zero_of_pow_sq`：`d ≡ 2 (mod 3)` 的结式和消失
  （缩放轨道 + `χ² ≠ 1` 的特征正交性），供下一剩余类使用；
* `AQ_eq_zero_of_monic_of_mod_sq`：`d ≡ 2 (mod 3)` 时 `A_n = 0 (n ≥ d)`；
* `Pser_map_pow_eq_Pser_roots_K_gen`：幂和级数的塔对齐（任意 `d`，以 `hvan` 为输入）；
* `norm_AQ_leading_of_base_change_cubic_core`：以 `hvan`、`hvanK`、`K` 上首项系数
  为输入的通用下降核心；
* `norm_AQ_leading_of_base_change_cubic_d1` / `_d2`：两个剩余类的实例。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-! ## `d ≡ 2 (mod 3)` 的结式和消失 -/

/-- **外层结式和为零（`χ^d = χ²` 版）**：`φ ≠ 1`、`φ³ = 1`、`χ^d = χ²`（逐点）时
`Σ_{deg r < d} φ(Res(D,r)) = 0`。 -/
theorem sum_degreeLT_resultant_eq_zero_of_pow_sq {φ : MulChar kˣ ℂ} (hφ1 : φ ≠ 1)
    (hφ3 : φ ^ 3 = 1) {D : k[X]} (hD : D.Monic) {d : ℕ} (hdeg : D.natDegree = d)
    (hpow : ∀ x : k, kummerChar φ x ^ d = (kummerChar φ x) ^ 2) :
    (∑ r : Polynomial.degreeLT k d, kummerChar φ (Polynomial.resultant D r.1)) = 0 := by
  classical
  set S : ℂ := ∑ r : Polynomial.degreeLT k d,
    kummerChar φ (Polynomial.resultant D r.1) with hS
  have hstep : ∀ c : kˣ,
      (∑ r : Polynomial.degreeLT k d,
        kummerChar φ (Polynomial.resultant D (Polynomial.C (c : k) * r.1))) = S := by
    intro c
    refine Fintype.sum_equiv (scaleLT c d) _ _ (fun r => ?_)
    rfl
  have hhom : ∀ (c : kˣ) (r : Polynomial.degreeLT k d),
      kummerChar φ (Polynomial.resultant D (Polynomial.C (c : k) * r.1))
        = kummerChar φ ((c : k) ^ d) * kummerChar φ (Polynomial.resultant D r.1) := by
    intro c r
    rw [resultant_C_mul_eq D hD (Units.ne_zero c) r.1, hdeg, map_mul]
  have hconstSum : (∑ c : kˣ, ∑ r : Polynomial.degreeLT k d,
        kummerChar φ (Polynomial.resultant D (Polynomial.C (c : k) * r.1)))
      = (Fintype.card kˣ : ℂ) * S := by
    rw [Finset.sum_congr rfl (fun c _ => hstep c), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hdouble : (∑ c : kˣ, ∑ r : Polynomial.degreeLT k d,
        kummerChar φ (Polynomial.resultant D (Polynomial.C (c : k) * r.1)))
      = (∑ c : kˣ, kummerChar φ ((c : k) ^ d)) * S := by
    calc (∑ c : kˣ, ∑ r : Polynomial.degreeLT k d,
          kummerChar φ (Polynomial.resultant D (Polynomial.C (c : k) * r.1)))
        = ∑ c : kˣ, (kummerChar φ ((c : k) ^ d) * S) := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [hS, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun r _ => hhom c r)
      _ = (∑ c : kˣ, kummerChar φ ((c : k) ^ d)) * S := (Finset.sum_mul _ _ _).symm
  have hzero : (∑ c : kˣ, kummerChar φ ((c : k) ^ d)) = 0 := by
    have hφ2 : φ ^ 2 ≠ 1 := by
      intro h2
      apply hφ1
      calc φ = φ * 1 := (mul_one _).symm
        _ = φ * φ ^ 2 := by rw [h2]
        _ = φ ^ 3 := (pow_succ' _ 2).symm
        _ = 1 := hφ3
    have hterm : ∀ c : kˣ, kummerChar φ ((c : k) ^ d) = (φ ^ 2) c := by
      intro c
      have h := hpow (c : k)
      rw [kummerChar_apply_unit] at h
      have hck : (c : k) ^ d = ((c ^ d : kˣ) : k) := (Units.val_pow_eq_pow_val c d).symm
      rw [hck, kummerChar_apply_unit, map_pow,
        MulChar.pow_apply' φ (by norm_num : 2 ≠ 0) c]
      exact h
    rw [Finset.sum_congr rfl (fun c _ => hterm c), MulChar.sum_eq_zero_of_ne_one hφ2]
  have hcard : (Fintype.card kˣ : ℂ) * S = 0 := by
    rw [← hconstSum, hdouble, hzero, zero_mul]
  have hq1 : (Fintype.card kˣ : ℂ) ≠ 0 := by
    rw [Fintype.card_units]
    have hq : 1 < Fintype.card k := Fintype.one_lt_card
    have hpos : Fintype.card k - 1 ≠ 0 := by omega
    exact_mod_cast hpos
  exact (mul_eq_zero.mp hcard).resolve_left hq1

/-- **任意首一 `D` 的 Euler 系数消失（`d ≡ 2 (mod 3)`）**：`D` 首一、
`deg D = d ≡ 2 (mod 3)`、`φ³ = 1` 非平凡，则 `A_n = 0`（`n ≥ d`）。 -/
theorem AQ_eq_zero_of_monic_of_mod_sq {φ : MulChar kˣ ℂ} (hφ1 : φ ≠ 1) (hφ3 : φ ^ 3 = 1)
    {D : k[X]} (hD : D.Monic) {d : ℕ} (hdeg : D.natDegree = d) (hd1 : 1 ≤ d)
    (hdmod : d % 3 = 2) {n : ℕ} (hn : d ≤ n) :
    AQ (kummerRes φ D) n = 0 := by
  classical
  have hpow : ∀ x : k, kummerChar φ x ^ d = (kummerChar φ x) ^ 2 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, MulChar.map_zero, zero_pow (by omega : d ≠ 0),
        zero_pow (by norm_num : 2 ≠ 0)]
    · have hzd : kummerChar φ x ^ 3 = 1 := by
        have h := DFunLike.congr_fun (kummerChar_pow_three hφ3) x
        rwa [MulChar.pow_apply' (kummerChar φ) (by norm_num : (3 : ℕ) ≠ 0) x,
          MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)] at h
      have hd' : d = 3 * (d / 3) + 2 := by
        have h := Nat.mod_add_div d 3
        omega
      rw [hd', pow_add, pow_mul, hzd, one_pow, one_mul]
  have hneg : kummerChar φ (-1 : k) = 1 := kummerChar_neg_one_eq_one_of_pow_three hφ3
  have hAQ' : AQ (kummerRes φ D) n
      = ∑ f ∈ monicFinsetQ (k := k) n,
          kummerChar φ (Polynomial.resultant D f) := by
    rw [AQ]
    refine Finset.sum_congr rfl (fun f hf => ?_)
    obtain ⟨hfm, hfd⟩ := mem_monicFinsetQ.mp hf
    have hres : Polynomial.resultant f D
        = (-1 : k) ^ (n * d) * Polynomial.resultant D f := by
      have h1 : Polynomial.resultant f D = Polynomial.resultant f D n d := by
        rw [show Polynomial.resultant f D
            = Polynomial.resultant f D f.natDegree D.natDegree from rfl, hfd, hdeg]
      have h2 : Polynomial.resultant D f d n = Polynomial.resultant D f := by
        rw [show Polynomial.resultant D f
            = Polynomial.resultant D f D.natDegree f.natDegree from rfl, hdeg, hfd]
      rw [h1, Polynomial.resultant_comm f D n d, h2]
    calc kummerRes φ D f
        = kummerChar φ (Polynomial.resultant f D) := rfl
      _ = kummerChar φ ((-1 : k) ^ (n * d) * Polynomial.resultant D f) := by rw [hres]
      _ = kummerChar φ ((-1 : k) ^ (n * d)) * kummerChar φ (Polynomial.resultant D f) :=
            map_mul _ _ _
      _ = kummerChar φ (Polynomial.resultant D f) := by
            rw [map_pow, hneg, one_pow, one_mul]
  rw [hAQ', sum_monicFinsetQ n]
  have hchange : (∑ f : {f : k[X] // f.Monic ∧ f.natDegree = n},
        kummerChar φ (Polynomial.resultant D f.1))
      = ∑ q : Polynomial.degreeLT k d × {h : k[X] // h.Monic ∧ h.natDegree = n - d},
          kummerChar φ (Polynomial.resultant D (q.1.1 + D * q.2.1)) := by
    have h := Fintype.sum_equiv (monicParamEquiv hD hdeg hd1 hn).symm
      (fun q : Polynomial.degreeLT k d × {h : k[X] // h.Monic ∧ h.natDegree = n - d} =>
        kummerChar φ (Polynomial.resultant D (q.1.1 + D * q.2.1)))
      (fun f : {f : k[X] // f.Monic ∧ f.natDegree = n} =>
        kummerChar φ (Polynomial.resultant D f.1)) (fun q => rfl)
    exact h.symm
  have hinner : ∀ r : Polynomial.degreeLT k d,
      (∑ h : {h : k[X] // h.Monic ∧ h.natDegree = n - d},
        kummerChar φ (Polynomial.resultant D (r.1 + D * h.1)))
      = (Fintype.card k ^ (n - d)) * kummerChar φ (Polynomial.resultant D r.1) := by
    intro r
    have hr : r.1.natDegree < d := by
      rcases eq_or_ne r.1 0 with h0 | h0
      · rw [h0, Polynomial.natDegree_zero]
        omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (Polynomial.mem_degreeLT.mp r.2)
    have hconst : ∀ h : {h : k[X] // h.Monic ∧ h.natDegree = n - d},
        kummerChar φ (Polynomial.resultant D (r.1 + D * h.1))
          = kummerChar φ (Polynomial.resultant D r.1) := by
      intro h
      rw [resultant_add_mul_of_monic hD hdeg hr h.2.1.ne_zero]
    rw [Finset.sum_congr rfl (fun h _ => hconst h)]
    simp only [Finset.sum_const, Finset.card_univ, card_monic_natDegree, nsmul_eq_mul,
      Nat.cast_pow]
  rw [hchange, Fintype.sum_prod_type, Finset.sum_congr rfl (fun r _ => hinner r),
    ← Finset.mul_sum, sum_degreeLT_resultant_eq_zero_of_pow_sq hφ1 hφ3 hD hdeg hpow,
    mul_zero]

/-! ## 幂和级数的塔对齐（任意次数） -/

/-- **幂和级数的塔对齐（任意 `d`）**：`Pser(roots_k^N) = Pser(roots_K)`。 -/
theorem Pser_map_pow_eq_Pser_roots_K_gen (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra k K] [CharP K p] {N : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card k ^ N)
    {D : k[X]} (hD : D.Monic) {d : ℕ} (hdeg : D.natDegree = d) (hd1 : 1 ≤ d)
    {φ : Xm k 3}
    (hvan : ∀ n : ℕ, d ≤ n → AQ (kummerRes φ.1 D) n = 0)
    (hvanK : ∀ n : ℕ, d ≤ n →
      AQ (kummerRes (kummerNormXm (k := k) K φ).1 (D.map (algebraMap k K))) n = 0) :
    Pser ((RpolyK φ D d).roots.map fun a => a ^ N)
      = Pser (RpolyK (kummerNormXm (k := k) K φ) (D.map (algebraMap k K)) d).roots := by
  classical
  set ψb : Xm K 3 := kummerNormXm (k := k) K φ with hψb
  set DK : K[X] := D.map (algebraMap k K) with hDK
  have hDKdeg : DK.natDegree = d := by
    rw [hDK, Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap k K) (by
      rw [Polynomial.Monic.leadingCoeff hD]
      simp)]
    exact hdeg
  have hpos : 0 < D.natDegree := by rw [hdeg]; omega
  have hposK : 0 < DK.natDegree := by rw [hDKdeg]; omega
  have hcard_roots : (RpolyK φ D d).roots.card = d - 1 :=
    card_roots_RpolyK φ D hd1
  have hcard_rootsK : (RpolyK ψb DK d).roots.card = d - 1 :=
    card_roots_RpolyK ψb DK hd1
  ext j
  rcases j with _ | j
  · rw [coeff_zero_Pser, coeff_zero_Pser, Multiset.card_map, hcard_roots, hcard_rootsK]
  · rw [coeff_Pser, coeff_Pser]
    have hmap : (Multiset.map (fun a => a ^ (j + 1))
          (Multiset.map (fun a => a ^ N) (RpolyK φ D d).roots))
        = Multiset.map (fun a => a ^ (N * (j + 1))) (RpolyK φ D d).roots := by
      rw [Multiset.map_map]
      congr 1
      funext a
      rw [Function.comp_apply, pow_mul]
    rw [hmap]
    have hN1 : 1 ≤ N * (j + 1) := Nat.mul_pos (NeZero.pos N) (by omega)
    have hmap2 : Multiset.map (fun a => a ^ (N * (j + 1))) (RpolyK φ D d).roots
        = Multiset.map (fun a => a ^ (N * (j + 1) - 1 + 1)) (RpolyK φ D d).roots := by
      congr 1
      funext a
      rw [Nat.sub_add_cancel hN1]
    rw [hmap2]
    rw [sum_pow_roots_K φ D hpos hd1 hvan (N * (j + 1) - 1),
      sum_pow_roots_K ψb DK hposK hd1 hvanK j]
    have hBQ : BQ (kummerRes (↑ψb) DK) (j + 1)
        = BQ (kummerRes (↑φ) D) (N * (j + 1)) :=
      BQ_tower_eq_gen_kummer K hcardK φ.1 (j + 1) (D := D)
    rw [hBQ, Nat.sub_add_cancel hN1]

/-! ## 通用下降核心 -/

/-- **首项系数基变换下降（通用核心）**：输入两个域上的 `A_n` 消失与 `K` 上的
首项系数，输出基域的 `‖A_{d−1}‖ = (√q)^{d−1}`。 -/
theorem norm_AQ_leading_of_base_change_cubic_core (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Algebra k K] [CharP K p] {N : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card k ^ N)
    {D : k[X]} (hD : D.Monic) {d : ℕ} (hdeg : D.natDegree = d) (hd1 : 1 ≤ d)
    {φ : Xm k 3}
    (hvan : ∀ n : ℕ, d ≤ n → AQ (kummerRes φ.1 D) n = 0)
    (hvanK : ∀ n : ℕ, d ≤ n →
      AQ (kummerRes (kummerNormXm (k := k) K φ).1 (D.map (algebraMap k K))) n = 0)
    (hsplit : ‖AQ (kummerRes (kummerNormXm (k := k) K φ).1
        (D.map (algebraMap k K))) (d - 1)‖
      = (Real.sqrt (Fintype.card K)) ^ (d - 1)) :
    ‖AQ (kummerRes φ.1 D) (d - 1)‖ = (Real.sqrt (Fintype.card k)) ^ (d - 1) := by
  classical
  have hqpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  set ψb : Xm K 3 := kummerNormXm (k := k) K φ with hψb
  set DK : K[X] := D.map (algebraMap k K) with hDK
  have hDKmonic : DK.Monic := hD.map (algebraMap k K)
  have hDKdeg : DK.natDegree = d := by
    rw [hDK, Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap k K) (by
      rw [Polynomial.Monic.leadingCoeff hD]
      simp)]
    exact hdeg
  have hpos : 0 < D.natDegree := by rw [hdeg]; omega
  have hposK : 0 < DK.natDegree := by rw [hDKdeg]; omega
  have hcard_roots : (RpolyK φ D d).roots.card = d - 1 :=
    card_roots_RpolyK φ D hd1
  have hcard_rootsK : (RpolyK ψb DK d).roots.card = d - 1 :=
    card_roots_RpolyK ψb DK hd1
  -- `sN = roots^N`
  set sN : Multiset ℂ := (RpolyK φ D d).roots.map (fun a => a ^ N) with hsN
  have hsNcard : sN.card = d - 1 := by
    rw [hsN, Multiset.card_map, hcard_roots]
  -- Pser 对齐
  have hP : Pser sN = Pser (RpolyK ψb DK d).roots := by
    rw [hsN]
    exact Pser_map_pow_eq_Pser_roots_K_gen K hcardK hD hdeg hd1 hvan hvanK
  -- ODE 两侧
  have hid₁ : Lprod sN * Pser sN
      = PowerSeries.C ((d - 1 : ℕ) : ℂ) * Lprod sN
        - PowerSeries.X * (d⁄dX (Lprod sN)) := by
    have h := Lprod_mul_Pser sN
    simpa [hsNcard] using h
  have hid₂ : LserGenR ψb DK d * Pser sN
      = PowerSeries.C ((d - 1 : ℕ) : ℂ) * LserGenR ψb DK d
        - PowerSeries.X * (d⁄dX (LserGenR ψb DK d)) := by
    rw [hP, Pser_roots_eq_K ψb DK hposK hd1 hvanK]
    rw [show LserGenR ψb DK d * (PowerSeries.C ((RpolyK ψb DK d).roots.card : ℂ)
          - PowerSeries.X * BserK ψb DK)
        = PowerSeries.C ((RpolyK ψb DK d).roots.card : ℂ) * LserGenR ψb DK d
          - PowerSeries.X * (LserGenR ψb DK d * BserK ψb DK) by ring,
      LserGenR_mul_BserK ψb DK hposK hvanK]
    rw [hcard_rootsK]
  -- 常数项
  have h0₁ : PowerSeries.coeff 0 (Lprod sN) = 1 := coeff_zero_Lprod sN
  have h0₂ : PowerSeries.coeff 0 (LserGenR ψb DK d) = 1 := by
    rw [coeff_LserGenR hvanK, AQ_zero _ (kummerRes_one ψb.1 DK)]
  have hp0 : PowerSeries.coeff 0 (Pser sN) = ((d - 1 : ℕ) : ℂ) := by
    rw [coeff_zero_Pser, hsNcard]
  have hLN : Lprod sN = LserGenR ψb DK d := eq_of_mul_P_eq h0₁ h0₂ hp0 hid₁ hid₂
  -- 比较 `u^{d−1}` 系数
  have hcoef : (sN.map fun a => -a).prod = AQ (kummerRes ψb.1 DK) (d - 1) := by
    have h := congrArg (PowerSeries.coeff (d - 1)) hLN
    have h1 : PowerSeries.coeff (d - 1) (Lprod sN) = (sN.map fun a => -a).prod := by
      rw [← hsNcard]
      exact coeff_top_Lprod_gen sN
    have h2 : PowerSeries.coeff (d - 1) (LserGenR ψb DK d)
        = AQ (kummerRes ψb.1 DK) (d - 1) :=
      coeff_LserGenR hvanK (d - 1)
    rwa [h1, h2] at h
  -- 左端的显式值
  have htop : (sN.map fun a => -a).prod
      = (-1) ^ ((d - 1) * (N + 1)) * AQ (kummerRes φ.1 D) (d - 1) ^ N := by
    have hprodroots : (RpolyK φ D d).roots.prod
        = (-1) ^ (d - 1) * AQ (kummerRes φ.1 D) (d - 1) :=
      roots_prod_eq_K φ D hd1
    calc (sN.map fun a => -a).prod
        = (-1) ^ sN.card * sN.prod := by
          simp
      _ = (-1) ^ (d - 1) * ((RpolyK φ D d).roots.map (fun a => a ^ N)).prod := by
          rw [hsN, hsNcard]
      _ = (-1) ^ (d - 1) * (RpolyK φ D d).roots.prod ^ N := by
          rw [prod_map_pow']
      _ = (-1) ^ (d - 1)
            * ((-1) ^ (d - 1) * AQ (kummerRes φ.1 D) (d - 1)) ^ N := by
          rw [hprodroots]
      _ = (-1) ^ ((d - 1) * (N + 1)) * AQ (kummerRes φ.1 D) (d - 1) ^ N := by
          rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
          rw [show d - 1 + (d - 1) * N = (d - 1) * (N + 1) by ring]
  have hAK : AQ (kummerRes ψb.1 DK) (d - 1)
      = (-1) ^ ((d - 1) * (N + 1)) * AQ (kummerRes φ.1 D) (d - 1) ^ N := by
    rw [← hcoef, htop]
  -- 取模长
  have hAKnorm : ‖AQ (kummerRes ψb.1 DK) (d - 1)‖
      = ‖AQ (kummerRes φ.1 D) (d - 1)‖ ^ N := by
    rw [hAK, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hsqrtK : Real.sqrt (Fintype.card K) = (Real.sqrt (Fintype.card k)) ^ N := by
    rw [hcardK, Nat.cast_pow]
    exact sqrt_pow_nat (le_of_lt hqpos) N
  have hkey : ‖AQ (kummerRes φ.1 D) (d - 1)‖ ^ N
      = ((Real.sqrt (Fintype.card k)) ^ (d - 1)) ^ N := by
    rw [← hAKnorm, hsplit, hsqrtK, ← pow_mul, ← pow_mul, Nat.mul_comm]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (NeZero.ne N)).mp hkey

/-! ## 两个剩余类的实例 -/

/-- **`d ≡ 1 (mod 3)` 的首项系数基变换下降**：`‖A_{d−1}‖ = q^{(d−1)/2}`。 -/
theorem norm_AQ_leading_of_base_change_cubic_d1 (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Algebra k K] [CharP K p] {N : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card k ^ N)
    {D : k[X]} (hD : D.Monic) {d : ℕ} (hdeg : D.natDegree = d) (hd1 : 1 ≤ d)
    (hdmod : d % 3 = 1)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) (hφ3 : φ.1 ^ 3 = 1)
    {a : Fin d → K} (ha : Function.Injective a)
    (hDmap : D.map (algebraMap k K) = ∏ i, (Polynomial.X - Polynomial.C (a i))) :
    ‖AQ (kummerRes φ.1 D) (d - 1)‖ = (Real.sqrt (Fintype.card k)) ^ (d - 1) := by
  have hψ1 : (kummerNormXm (k := k) K φ).1 ≠ 1 := kummerNormCharUnit_ne_one φ.1 hφ1
  have hψ3 : (kummerNormXm (k := k) K φ).1 ^ 3 = 1 :=
    kummerNormCharUnit_pow_three φ.1 hφ3
  have hDKmonic : (D.map (algebraMap k K)).Monic := hD.map (algebraMap k K)
  have hDKdeg : (D.map (algebraMap k K)).natDegree = d := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap k K) (by
      rw [Polynomial.Monic.leadingCoeff hD]
      simp)]
    exact hdeg
  refine norm_AQ_leading_of_base_change_cubic_core K hcardK hD hdeg hd1
    (fun n hn => AQ_eq_zero_of_monic_of_mod hφ1 hφ3 hD hdeg hd1 hdmod hn)
    (fun n hn => AQ_eq_zero_of_monic_of_mod hψ1 hψ3 hDKmonic hDKdeg hd1 hdmod hn) ?_
  rw [hDmap]
  exact norm_AQ_leading_split_cubic (φ := (kummerNormXm (k := k) K φ).1) hψ1 hψ3 hd1 hdmod ha

/-- **`d ≡ 2 (mod 3)` 的首项系数基变换下降**：`‖A_{d−1}‖ = q^{(d−1)/2}`。 -/
theorem norm_AQ_leading_of_base_change_cubic_d2 (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Algebra k K] [CharP K p] {N : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card k ^ N)
    {D : k[X]} (hD : D.Monic) {d : ℕ} (hdeg : D.natDegree = d) (hd1 : 1 ≤ d)
    (hdmod : d % 3 = 2)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) (hφ3 : φ.1 ^ 3 = 1)
    {a : Fin d → K} (ha : Function.Injective a)
    (hDmap : D.map (algebraMap k K) = ∏ i, (Polynomial.X - Polynomial.C (a i))) :
    ‖AQ (kummerRes φ.1 D) (d - 1)‖ = (Real.sqrt (Fintype.card k)) ^ (d - 1) := by
  have hψ1 : (kummerNormXm (k := k) K φ).1 ≠ 1 := kummerNormCharUnit_ne_one φ.1 hφ1
  have hψ3 : (kummerNormXm (k := k) K φ).1 ^ 3 = 1 :=
    kummerNormCharUnit_pow_three φ.1 hφ3
  have hDKmonic : (D.map (algebraMap k K)).Monic := hD.map (algebraMap k K)
  have hDKdeg : (D.map (algebraMap k K)).natDegree = d := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap k K) (by
      rw [Polynomial.Monic.leadingCoeff hD]
      simp)]
    exact hdeg
  refine norm_AQ_leading_of_base_change_cubic_core K hcardK hD hdeg hd1
    (fun n hn => AQ_eq_zero_of_monic_of_mod_sq hφ1 hφ3 hD hdeg hd1 hdmod hn)
    (fun n hn => AQ_eq_zero_of_monic_of_mod_sq hψ1 hψ3 hDKmonic hDKdeg hd1 hdmod hn) ?_
  rw [hDmap]
  exact norm_AQ_leading_split_cubic_d2 (φ := (kummerNormXm (k := k) K φ).1) hψ1 hψ3 hd1
    hdmod ha

/-! ## 分裂域存在性与无条件首项系数 -/

/-- 平方自由首一 `D` 在其分裂域上分解为互异线性因子（`Fin d` 形式）。 -/
theorem exists_roots_of_squarefree {D : k[X]} {d : ℕ} (hD : D.Monic)
    (hdeg : D.natDegree = d) (hsf : Squarefree D) :
    ∃ a : Fin d → Polynomial.SplittingField D, Function.Injective a ∧
      D.map (algebraMap k (Polynomial.SplittingField D))
        = ∏ i, (Polynomial.X - Polynomial.C (a i)) := by
  classical
  haveI : Fintype (Polynomial.SplittingField D) := Fintype.ofFinite _
  haveI : DecidableEq (Polynomial.SplittingField D) := Classical.decEq _
  have hdegK : (D.map (algebraMap k (Polynomial.SplittingField D))).natDegree = d := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap k _) (by
      rw [Polynomial.Monic.leadingCoeff hD]
      simp)]
    exact hdeg
  have hsplits : (D.map (algebraMap k (Polynomial.SplittingField D))).Splits :=
    Polynomial.SplittingField.splits D
  have hsepF : D.Separable := PerfectField.separable_iff_squarefree.mpr hsf
  have hsep : (D.map (algebraMap k (Polynomial.SplittingField D))).Separable := by
    rwa [Polynomial.separable_map]
  have hnodup : (D.map (algebraMap k (Polynomial.SplittingField D))).roots.Nodup :=
    Polynomial.nodup_roots hsep
  have hcard : (D.map (algebraMap k (Polynomial.SplittingField D))).roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, hdegK]
  set s : Multiset (Polynomial.SplittingField D) :=
    (D.map (algebraMap k (Polynomial.SplittingField D))).roots with hs
  have hscard : s.card = d := by rw [hs, hcard]
  set t : Finset (Polynomial.SplittingField D) := s.toFinset with ht
  have htval : t.val = s := by rw [ht, Multiset.toFinset_val, hnodup.dedup]
  have htcard : t.card = d := by
    have : t.card = s.card := congrArg Multiset.card htval
    rw [this, hscard]
  let e : t ≃ Fin d := Fintype.equivFinOfCardEq (α := t) (by rw [Fintype.card_coe, htcard])
  let a : Fin d → Polynomial.SplittingField D := fun i => (e.symm i).1
  have ha : Function.Injective a := by
    intro i j hij
    have h1 : e.symm i = e.symm j := Subtype.ext hij
    exact e.symm.injective h1
  have hprod : D.map (algebraMap k (Polynomial.SplittingField D))
      = (s.map fun x => Polynomial.X - Polynomial.C x).prod := by
    rw [hs]
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hD.map _) (by
      rw [hcard, hdegK])).symm
  have htoFinset : (s.map fun x => Polynomial.X - Polynomial.C x).prod
      = ∏ x ∈ t, (Polynomial.X - Polynomial.C x) := by
    rw [Finset.prod_eq_multiset_prod, htval]
  have hbij : (∏ i : Fin d, (Polynomial.X - Polynomial.C (a i)))
      = ∏ x ∈ t, (Polynomial.X - Polynomial.C x) := by
    refine Finset.prod_bij (fun i _ => a i) ?_ ?_ ?_ ?_
    · intro i _
      exact (e.symm i).2
    · intro i j _ _ hij
      exact ha hij
    · intro x hx
      refine ⟨e ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      show ((e.symm (e ⟨x, hx⟩) : ↥t) : Polynomial.SplittingField D) = x
      rw [Equiv.symm_apply_apply]
    · intro i _
      rfl
  exact ⟨a, ha, by rw [hprod, htoFinset, ← hbij]⟩

/-- **平方自由首一 `D` 的无条件首项系数（`d ≡ 1 (mod 3)`）**：
`‖A_{d−1}‖ = q^{(d−1)/2}`。 -/
theorem norm_AQ_leading_of_squarefree_cubic_d1 (p : ℕ) [Fact p.Prime] [CharP k p]
    {D : k[X]} {d : ℕ} (hD : D.Monic)
    (hdeg : D.natDegree = d) (hd1 : 1 ≤ d) (hdmod : d % 3 = 1) (hsf : Squarefree D)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) :
    ‖AQ (kummerRes φ.1 D) (d - 1)‖ = (Real.sqrt (Fintype.card k)) ^ (d - 1) := by
  have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
  let K := Polynomial.SplittingField D
  haveI : Fintype K := Fintype.ofFinite _
  haveI : DecidableEq K := Classical.decEq _
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  set N : ℕ := Module.finrank k K with hN
  haveI : NeZero N := ⟨Module.finrank_pos.ne'⟩
  have hcardK : Fintype.card K = Fintype.card k ^ N := Module.card_eq_pow_finrank
  obtain ⟨a, ha, hDmap⟩ := exists_roots_of_squarefree (k := k) hD hdeg hsf
  exact norm_AQ_leading_of_base_change_cubic_d1 K hcardK hD hdeg hd1 hdmod hφ1 hφ3 ha hDmap

/-- **平方自由首一 `D` 的无条件首项系数（`d ≡ 2 (mod 3)`）**：
`‖A_{d−1}‖ = q^{(d−1)/2}`。 -/
theorem norm_AQ_leading_of_squarefree_cubic_d2 (p : ℕ) [Fact p.Prime] [CharP k p]
    {D : k[X]} {d : ℕ} (hD : D.Monic)
    (hdeg : D.natDegree = d) (hd1 : 1 ≤ d) (hdmod : d % 3 = 2) (hsf : Squarefree D)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) :
    ‖AQ (kummerRes φ.1 D) (d - 1)‖ = (Real.sqrt (Fintype.card k)) ^ (d - 1) := by
  have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
  let K := Polynomial.SplittingField D
  haveI : Fintype K := Fintype.ofFinite _
  haveI : DecidableEq K := Classical.decEq _
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  set N : ℕ := Module.finrank k K with hN
  haveI : NeZero N := ⟨Module.finrank_pos.ne'⟩
  have hcardK : Fintype.card K = Fintype.card k ^ N := Module.card_eq_pow_finrank
  obtain ⟨a, ha, hDmap⟩ := exists_roots_of_squarefree (k := k) hD hdeg hsf
  exact norm_AQ_leading_of_base_change_cubic_d2 K hcardK hD hdeg hd1 hdmod hφ1 hφ3 ha hDmap

end Kummer
end FormalDerivativeRiemann
