import FormalDerivativeRiemann.KummerTowerGen
import FormalDerivativeRiemann.KummerSplitRHGen
import FormalDerivativeRiemann.KummerQuarticSplitLead
import FormalDerivativeRiemann.KummerAQVanishingGen
import FormalDerivativeRiemann.KummerPowerSumBound
import FormalDerivativeRiemann.LeadingGeneral

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 不可约四次首项系数的基变换下降（逻辑块 S7c-2）

设 `D` 平方自由四次、在某常域扩张 `K`（`#K = q^N`）上分裂：
`D_K = ∏_{i∈Fin 4}(X − a_i)`。由 S6c（`K` 上分次模）`‖A_3^K‖ = q^{3N/2}`；
本块用 S7c-1 的塔对齐把它搬回基域：

* `kummerNormXm`：`φ∘N_{K/k}` 作为 `Xm K 3`（由 `φ³=1` 推 `(φ∘N)³=1`）；
* `Pser_map_pow_eq_Pser_roots_K`：`Pser(roots^N) = Pser(roots_K)`
  （塔对齐 + S6h 的双边 Newton 恒等式）；
* `norm_AQ_three_of_base_change_quartic`：**`‖A_3‖ = q^{3/2}`**。

证明链（照搬 `LeadingGeneral.AQ_abs_of_split_extension`）：
`eq_of_mul_P_eq`（幂和决定 L）给 `L_K = ∏(1 − α_i^N u)`；
比较 `u³` 系数与 Vieta 得 `A_3^K = −(−1)^N A_3^N`；取模长开 `N` 次方。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-! ## `φ∘N` 作为 `Xm K 3` -/

/-- `φ∘N_{K/k}` 打包为 `Xm K 3`（`φ³ = 1 ⇒ (φ∘N)³ = 1`）。 -/
noncomputable def kummerNormXm (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra k K] (φ : Xm k 3) : Xm K 3 :=
  ⟨kummerNormCharUnit (k := k) (K := K) φ.1, by
    simpa [kummerSubgroup] using kummerNormCharUnit_pow_three φ.1 φ.2⟩

theorem kummerNormXm_val (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra k K] (φ : Xm k 3) :
    (kummerNormXm (k := k) K φ).1 = kummerNormCharUnit (k := k) (K := K) φ.1 := rfl

/-! ## `Pser` 的塔对齐 -/

/-- **幂和级数的塔对齐**：`Pser(roots_k^N) = Pser(roots_K)`。 -/
theorem Pser_map_pow_eq_Pser_roots_K (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra k K] [CharP K p] {N : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card k ^ N)
    {D : k[X]} (hD : D.Monic) (hdeg : D.natDegree = 4)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) (hφ3 : φ.1 ^ 3 = 1) :
    Pser ((RpolyK φ D 4).roots.map fun a => a ^ N)
      = Pser (RpolyK (kummerNormXm (k := k) K φ) (D.map (algebraMap k K)) 4).roots := by
  classical
  set ψb : Xm K 3 := kummerNormXm (k := k) K φ with hψb
  set DK : K[X] := D.map (algebraMap k K) with hDK
  have hψ1 : ψb.1 ≠ 1 := kummerNormCharUnit_ne_one φ.1 hφ1
  have hψ3 : ψb.1 ^ 3 = 1 := kummerNormCharUnit_pow_three φ.1 hφ3
  have hDKmonic : DK.Monic := hD.map (algebraMap k K)
  have hDKdeg : DK.natDegree = 4 := by
    rw [hDK, Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap k K) (by
      rw [Polynomial.Monic.leadingCoeff hD]
      simp)]
    exact hdeg
  have hpos : 0 < D.natDegree := by rw [hdeg]; norm_num
  have hposK : 0 < DK.natDegree := by rw [hDKdeg]; norm_num
  have hvan : ∀ n : ℕ, 4 ≤ n → AQ (kummerRes φ.1 D) n = 0 :=
    fun n hn => AQ_eq_zero_of_monic_of_mod hφ1 hφ3 hD hdeg (by norm_num) (by norm_num) hn
  have hvanK : ∀ n : ℕ, 4 ≤ n → AQ (kummerRes ψb.1 DK) n = 0 :=
    fun n hn => AQ_eq_zero_of_monic_of_mod hψ1 hψ3 hDKmonic hDKdeg (by norm_num)
      (by norm_num) hn
  have hcard_roots : (RpolyK φ D 4).roots.card = 3 := by
    rw [card_roots_RpolyK φ D (by norm_num : 1 ≤ 4)]
  have hcard_rootsK : (RpolyK ψb DK 4).roots.card = 3 := by
    rw [card_roots_RpolyK ψb DK (by norm_num : 1 ≤ 4)]
  ext j
  rcases j with _ | j
  · rw [coeff_zero_Pser, coeff_zero_Pser, Multiset.card_map, hcard_roots, hcard_rootsK]
  · rw [coeff_Pser, coeff_Pser]
    have hmap : (Multiset.map (fun a => a ^ (j + 1))
          (Multiset.map (fun a => a ^ N) (RpolyK φ D 4).roots))
        = Multiset.map (fun a => a ^ (N * (j + 1))) (RpolyK φ D 4).roots := by
      rw [Multiset.map_map]
      congr 1
      funext a
      rw [Function.comp_apply, pow_mul]
    rw [hmap]
    have hN1 : 1 ≤ N * (j + 1) := Nat.mul_pos (NeZero.pos N) (by omega)
    have hmap2 : Multiset.map (fun a => a ^ (N * (j + 1))) (RpolyK φ D 4).roots
        = Multiset.map (fun a => a ^ (N * (j + 1) - 1 + 1)) (RpolyK φ D 4).roots := by
      congr 1
      funext a
      rw [Nat.sub_add_cancel hN1]
    rw [hmap2]
    rw [sum_pow_roots_K φ D hpos (by norm_num : 1 ≤ 4) hvan (N * (j + 1) - 1),
      sum_pow_roots_K ψb DK hposK (by norm_num : 1 ≤ 4) hvanK j]
    have hBQ : BQ (kummerRes (↑ψb) DK) (j + 1)
        = BQ (kummerRes (↑φ) D) (N * (j + 1)) :=
      BQ_tower_eq_gen_kummer K hcardK φ.1 (j + 1) (D := D)
    rw [hBQ, Nat.sub_add_cancel hN1]

/-! ## 基变换下降 -/

/-- **不可约四次首项系数的基变换下降**：若 `D` 平方自由四次在常域扩张
`K`（`#K = q^N`）上分裂为互异线性因子，则 `‖A_3‖ = q^{3/2}`。 -/
theorem norm_AQ_three_of_base_change_quartic (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Algebra k K] [CharP K p] {N : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card k ^ N)
    {D : k[X]} (hD : D.Monic) (hdeg : D.natDegree = 4)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1) (hφ3 : φ.1 ^ 3 = 1)
    {a : Fin 4 → K} (ha : Function.Injective a)
    (hDmap : D.map (algebraMap k K) = ∏ i, (Polynomial.X - Polynomial.C (a i))) :
    ‖AQ (kummerRes φ.1 D) 3‖ = (Real.sqrt (Fintype.card k)) ^ 3 := by
  classical
  have hqpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  set ψb : Xm K 3 := kummerNormXm (k := k) K φ with hψb
  set DK : K[X] := D.map (algebraMap k K) with hDK
  have hψ1 : ψb.1 ≠ 1 := kummerNormCharUnit_ne_one φ.1 hφ1
  have hψ3 : ψb.1 ^ 3 = 1 := kummerNormCharUnit_pow_three φ.1 hφ3
  have hDKmonic : DK.Monic := hD.map (algebraMap k K)
  have hDKdeg : DK.natDegree = 4 := by
    rw [hDK, Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap k K) (by
      rw [Polynomial.Monic.leadingCoeff hD]
      simp)]
    exact hdeg
  have hpos : 0 < D.natDegree := by rw [hdeg]; norm_num
  have hposK : 0 < DK.natDegree := by rw [hDKdeg]; norm_num
  have hvan : ∀ n : ℕ, 4 ≤ n → AQ (kummerRes φ.1 D) n = 0 :=
    fun n hn => AQ_eq_zero_of_monic_of_mod hφ1 hφ3 hD hdeg (by norm_num) (by norm_num) hn
  have hvanK : ∀ n : ℕ, 4 ≤ n → AQ (kummerRes ψb.1 DK) n = 0 :=
    fun n hn => AQ_eq_zero_of_monic_of_mod hψ1 hψ3 hDKmonic hDKdeg (by norm_num)
      (by norm_num) hn
  have hcard_roots : (RpolyK φ D 4).roots.card = 3 := by
    rw [card_roots_RpolyK φ D (by norm_num : 1 ≤ 4)]
  have hcard_rootsK : (RpolyK ψb DK 4).roots.card = 3 := by
    rw [card_roots_RpolyK ψb DK (by norm_num : 1 ≤ 4)]
  -- `sN = roots^N`
  set sN : Multiset ℂ := (RpolyK φ D 4).roots.map (fun a => a ^ N) with hsN
  have hsNcard : sN.card = 3 := by
    rw [hsN, Multiset.card_map, hcard_roots]
  -- Pser 对齐
  have hP : Pser sN = Pser (RpolyK ψb DK 4).roots := by
    rw [hsN]
    exact Pser_map_pow_eq_Pser_roots_K K hcardK hD hdeg hφ1 hφ3
  -- ODE 两侧
  have hid₁ : Lprod sN * Pser sN
      = PowerSeries.C (3 : ℂ) * Lprod sN - PowerSeries.X * (d⁄dX (Lprod sN)) := by
    have h := Lprod_mul_Pser sN
    simpa [hsNcard] using h
  have hid₂ : LserGenR ψb DK 4 * Pser sN
      = PowerSeries.C (3 : ℂ) * LserGenR ψb DK 4
        - PowerSeries.X * (d⁄dX (LserGenR ψb DK 4)) := by
    rw [hP, Pser_roots_eq_K ψb DK hposK (r := 4) (by norm_num) hvanK]
    rw [show LserGenR ψb DK 4 * (PowerSeries.C ((RpolyK ψb DK 4).roots.card : ℂ)
          - PowerSeries.X * BserK ψb DK)
        = PowerSeries.C ((RpolyK ψb DK 4).roots.card : ℂ) * LserGenR ψb DK 4
          - PowerSeries.X * (LserGenR ψb DK 4 * BserK ψb DK) by ring,
      LserGenR_mul_BserK ψb DK hposK hvanK]
    rw [hcard_rootsK]
    norm_num
  -- 常数项
  have h0₁ : PowerSeries.coeff 0 (Lprod sN) = 1 := coeff_zero_Lprod sN
  have h0₂ : PowerSeries.coeff 0 (LserGenR ψb DK 4) = 1 := by
    rw [coeff_LserGenR hvanK, AQ_zero _ (kummerRes_one ψb.1 DK)]
  have hp0 : PowerSeries.coeff 0 (Pser sN) = (3 : ℂ) := by
    rw [coeff_zero_Pser, hsNcard]
    norm_num
  have hLN : Lprod sN = LserGenR ψb DK 4 := eq_of_mul_P_eq h0₁ h0₂ hp0 hid₁ hid₂
  -- 比较 `u³` 系数
  have hcoef : (sN.map fun a => -a).prod = AQ (kummerRes ψb.1 DK) 3 := by
    have h := congrArg (PowerSeries.coeff 3) hLN
    have h1 : PowerSeries.coeff 3 (Lprod sN) = (sN.map fun a => -a).prod := by
      rw [← hsNcard]
      exact coeff_top_Lprod_gen sN
    have h2 : PowerSeries.coeff 3 (LserGenR ψb DK 4) = AQ (kummerRes ψb.1 DK) 3 :=
      coeff_LserGenR hvanK 3
    rwa [h1, h2] at h
  -- 左端的显式值
  have htop : (sN.map fun a => -a).prod
      = -((-1 : ℂ) ^ N * AQ (kummerRes φ.1 D) 3 ^ N) := by
    have hsign : ((-1 : ℂ) ^ sN.card) = -1 := by
      rw [hsNcard]
      norm_num
    have hprodroots : (RpolyK φ D 4).roots.prod = -AQ (kummerRes φ.1 D) 3 := by
      rw [roots_prod_eq_K φ D (by norm_num : 1 ≤ 4)]
      norm_num
    calc (sN.map fun a => -a).prod
        = (-1 : ℂ) ^ sN.card * sN.prod := by
          simpa using Multiset.prod_map_neg sN
      _ = (-1) * ((RpolyK φ D 4).roots.map (fun a => a ^ N)).prod := by
          rw [hsign, hsN]
      _ = (-1) * (RpolyK φ D 4).roots.prod ^ N := by rw [prod_map_pow']
      _ = (-1) * (-AQ (kummerRes φ.1 D) 3) ^ N := by rw [hprodroots]
      _ = -((-1 : ℂ) ^ N * AQ (kummerRes φ.1 D) 3 ^ N) := by
          rw [show (-AQ (kummerRes φ.1 D) 3) = (-1) * AQ (kummerRes φ.1 D) 3 by ring,
            mul_pow]
          ring
  have hAK : AQ (kummerRes ψb.1 DK) 3
      = -((-1 : ℂ) ^ N * AQ (kummerRes φ.1 D) 3 ^ N) := by
    rw [← hcoef, htop]
  -- `K` 上的首项系数（S6c）
  have hDKfac : DK = ∏ i, (Polynomial.X - Polynomial.C (a i)) := by
    rw [hDK]
    exact hDmap
  have hnormK : ‖AQ (kummerRes ψb.1 DK) 3‖ = (Real.sqrt (Fintype.card K)) ^ 3 := by
    rw [hDKfac]
    exact norm_AQ_leading_split_cubic (φ := ψb.1) hψ1 hψ3 (by norm_num : 1 ≤ 4)
      (by norm_num : 4 % 3 = 1) ha
  -- 取模长
  have hAKnorm : ‖AQ (kummerRes ψb.1 DK) 3‖ = ‖AQ (kummerRes φ.1 D) 3‖ ^ N := by
    rw [hAK, norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow]
  have hsqrtK : Real.sqrt (Fintype.card K) = (Real.sqrt (Fintype.card k)) ^ N := by
    rw [hcardK, Nat.cast_pow]
    exact sqrt_pow_nat (le_of_lt hqpos) N
  have hkey : ‖AQ (kummerRes φ.1 D) 3‖ ^ N = ((Real.sqrt (Fintype.card k)) ^ 3) ^ N := by
    rw [← hAKnorm, hnormK, hsqrtK]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (NeZero.ne N)).mp hkey

end Kummer
end FormalDerivativeRiemann
