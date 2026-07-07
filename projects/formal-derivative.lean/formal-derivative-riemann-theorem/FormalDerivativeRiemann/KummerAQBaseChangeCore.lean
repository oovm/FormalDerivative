import FormalDerivativeRiemann.KummerPowerSumBound

set_option maxHeartbeats 8000000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# 首项系数的 Newton 基变换下降核心

该模块不依赖具体阶数 `m=3`，也不依赖三次首项 Gauss 和公式。
调用者提供两侧的 `AQ` 消失性、`BQ` 塔关系和扩域首项模长。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **幂和级数的塔对齐**：`Pser(roots_k^N) = Pser(roots_K)`。 -/
theorem Pser_map_pow_eq_Pser_roots_K_of_BQ (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra k K] [CharP K p] {N : ℕ} [NeZero N]
    {D : k[X]} (hD : D.Monic) {d m : ℕ} (hdeg : D.natDegree = d) (hd1 : 1 ≤ d)
    {φ : Xm k m} {ψ : Xm K m}
    (hBQ : ∀ j : ℕ, BQ (kummerRes ψ.1 (D.map (algebraMap k K))) (j + 1)
      = BQ (kummerRes φ.1 D) (N * (j + 1)))
    (hvan : ∀ n : ℕ, d ≤ n → AQ (kummerRes φ.1 D) n = 0)
    (hvanK : ∀ n : ℕ, d ≤ n →
      AQ (kummerRes ψ.1 (D.map (algebraMap k K))) n = 0) :
    Pser ((RpolyK φ D d).roots.map fun a => a ^ N)
      = Pser (RpolyK ψ (D.map (algebraMap k K)) d).roots := by
  classical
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
  have hcard_rootsK : (RpolyK ψ DK d).roots.card = d - 1 :=
    card_roots_RpolyK ψ DK hd1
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
      sum_pow_roots_K ψ DK hposK hd1 hvanK j]
    rw [hBQ j, Nat.sub_add_cancel hN1]

/-- **首项系数基变换下降核心**。 -/
theorem norm_AQ_leading_of_base_change_core (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Algebra k K] [CharP K p] {N : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card k ^ N)
    {D : k[X]} (hD : D.Monic) {d m : ℕ} (hdeg : D.natDegree = d) (hd1 : 1 ≤ d)
    {φ : Xm k m} {ψ : Xm K m}
    (hBQ : ∀ j : ℕ, BQ (kummerRes ψ.1 (D.map (algebraMap k K))) (j + 1)
      = BQ (kummerRes φ.1 D) (N * (j + 1)))
    (hvan : ∀ n : ℕ, d ≤ n → AQ (kummerRes φ.1 D) n = 0)
    (hvanK : ∀ n : ℕ, d ≤ n →
      AQ (kummerRes ψ.1 (D.map (algebraMap k K))) n = 0)
    (hsplit : ‖AQ (kummerRes ψ.1 (D.map (algebraMap k K))) (d - 1)‖
      = (Real.sqrt (Fintype.card K)) ^ (d - 1)) :
    ‖AQ (kummerRes φ.1 D) (d - 1)‖ = (Real.sqrt (Fintype.card k)) ^ (d - 1) := by
  classical
  have hqpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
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
  have hcard_rootsK : (RpolyK ψ DK d).roots.card = d - 1 :=
    card_roots_RpolyK ψ DK hd1
  set sN : Multiset ℂ := (RpolyK φ D d).roots.map (fun a => a ^ N) with hsN
  have hsNcard : sN.card = d - 1 := by
    rw [hsN, Multiset.card_map, hcard_roots]
  have hP : Pser sN = Pser (RpolyK ψ DK d).roots := by
    rw [hsN]
    exact Pser_map_pow_eq_Pser_roots_K_of_BQ K hD hdeg hd1 hBQ hvan hvanK
  have hid₁ : Lprod sN * Pser sN
      = PowerSeries.C ((d - 1 : ℕ) : ℂ) * Lprod sN
        - PowerSeries.X * (d⁄dX (Lprod sN)) := by
    have h := Lprod_mul_Pser sN
    simpa [hsNcard] using h
  have hid₂ : LserGenR ψ DK d * Pser sN
      = PowerSeries.C ((d - 1 : ℕ) : ℂ) * LserGenR ψ DK d
        - PowerSeries.X * (d⁄dX (LserGenR ψ DK d)) := by
    rw [hP, Pser_roots_eq_K ψ DK hposK hd1 hvanK]
    rw [show LserGenR ψ DK d * (PowerSeries.C ((RpolyK ψ DK d).roots.card : ℂ)
          - PowerSeries.X * BserK ψ DK)
        = PowerSeries.C ((RpolyK ψ DK d).roots.card : ℂ) * LserGenR ψ DK d
          - PowerSeries.X * (LserGenR ψ DK d * BserK ψ DK) by ring,
      LserGenR_mul_BserK ψ DK hposK hvanK]
    rw [hcard_rootsK]
  have h0₁ : PowerSeries.coeff 0 (Lprod sN) = 1 := coeff_zero_Lprod sN
  have h0₂ : PowerSeries.coeff 0 (LserGenR ψ DK d) = 1 := by
    rw [coeff_LserGenR hvanK, AQ_zero _ (kummerRes_one ψ.1 DK)]
  have hp0 : PowerSeries.coeff 0 (Pser sN) = ((d - 1 : ℕ) : ℂ) := by
    rw [coeff_zero_Pser, hsNcard]
  have hLN : Lprod sN = LserGenR ψ DK d := eq_of_mul_P_eq h0₁ h0₂ hp0 hid₁ hid₂
  have hcoef : (sN.map fun a => -a).prod = AQ (kummerRes ψ.1 DK) (d - 1) := by
    have h := congrArg (PowerSeries.coeff (d - 1)) hLN
    have h1 : PowerSeries.coeff (d - 1) (Lprod sN) = (sN.map fun a => -a).prod := by
      rw [← hsNcard]
      exact coeff_top_Lprod_gen sN
    have h2 : PowerSeries.coeff (d - 1) (LserGenR ψ DK d)
        = AQ (kummerRes ψ.1 DK) (d - 1) := coeff_LserGenR hvanK (d - 1)
    rwa [h1, h2] at h
  have htop : (sN.map fun a => -a).prod
      = (-1) ^ ((d - 1) * (N + 1)) * AQ (kummerRes φ.1 D) (d - 1) ^ N := by
    have hprodroots : (RpolyK φ D d).roots.prod
        = (-1) ^ (d - 1) * AQ (kummerRes φ.1 D) (d - 1) := roots_prod_eq_K φ D hd1
    calc (sN.map fun a => -a).prod
        = (-1) ^ sN.card * sN.prod := by simp
      _ = (-1) ^ (d - 1) * ((RpolyK φ D d).roots.map (fun a => a ^ N)).prod := by
          rw [hsN, hsNcard]
      _ = (-1) ^ (d - 1) * (RpolyK φ D d).roots.prod ^ N := by rw [prod_map_pow']
      _ = (-1) ^ (d - 1)
            * ((-1) ^ (d - 1) * AQ (kummerRes φ.1 D) (d - 1)) ^ N := by rw [hprodroots]
      _ = (-1) ^ ((d - 1) * (N + 1)) * AQ (kummerRes φ.1 D) (d - 1) ^ N := by
          rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
          rw [show d - 1 + (d - 1) * N = (d - 1) * (N + 1) by ring]
  have hAK : AQ (kummerRes ψ.1 DK) (d - 1)
      = (-1) ^ ((d - 1) * (N + 1)) * AQ (kummerRes φ.1 D) (d - 1) ^ N := by
    rw [← hcoef, htop]
  have hAKnorm : ‖AQ (kummerRes ψ.1 DK) (d - 1)‖
      = ‖AQ (kummerRes φ.1 D) (d - 1)‖ ^ N := by
    rw [hAK, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hsqrtK : Real.sqrt (Fintype.card K) = (Real.sqrt (Fintype.card k)) ^ N := by
    rw [hcardK, Nat.cast_pow]
    exact sqrt_pow_nat (le_of_lt hqpos) N
  have hkey : ‖AQ (kummerRes φ.1 D) (d - 1)‖ ^ N
      = ((Real.sqrt (Fintype.card k)) ^ (d - 1)) ^ N := by
    rw [← hAKnorm, hsplit, hsqrtK, ← pow_mul, ← pow_mul, Nat.mul_comm]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (NeZero.ne N)).mp hkey

end Kummer
end FormalDerivativeRiemann
