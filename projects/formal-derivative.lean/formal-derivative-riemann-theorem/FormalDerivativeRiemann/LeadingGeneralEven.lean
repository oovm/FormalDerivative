import FormalDerivativeRiemann.LeadingGeneral
import FormalDerivativeRiemann.SplitLeadEven
import FormalDerivativeRiemann.EvenWitnessCRT

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 偶数次模的首项系数：`‖A_{d−1}‖ = q^g`

块 B 的偶数次版本（`d = 2g+2`，`g ≥ 0`）。与奇数次 `LeadingGeneral` 的差别只有两处：

* 消失性 `A_n = 0 (n ≥ d)` 不再来自 `Odd d`，而来自偶数次的见证元
  （`EvenWitnessCRT.exists_witness_etaQ` + `EvenWitness.AQ_chiResC_eq_zero_of_witness`），
  故全部 `_gen` 版本的幂和机器可用；
* 常域塔对齐后比较 `u^{d−1}` 系数时，`sN.card = d − 1` 为**奇**数，于是
  `∏(−α^N) = −(∏α)^N = −(−1)^N (A_{d−1})^N`（`(−1)^{d−1} = −1`）——
  多出的符号在取模长时消失。

分裂情形的取值由 `SplitLeadEven.AQ_split_abs_even` 提供。

* `Lser_mul_Pser_roots_gen`、`Pser_map_pow_eq_Pser_roots_gen`：消失性版本的对齐；
* `AQ_abs_of_split_extension_even`：分裂证书形式；
* `norm_AQ_leading_of_squarefree_even`：`D` 首一、平方自由、`deg D = 2g+2` 时
  `‖A_{2g+1}‖ = q^g`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset PowerSeries
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p m : ℕ} [Fact p.Prime] [CharP F p]

/-! ## 消失性版本的对数导数对齐 -/

/-- `Lser` 满足 `L·P = m·L − uL′`（消失性版本）。 -/
theorem Lser_mul_Pser_roots_gen {D : F[X]} {d : ℕ} (hpos : 0 < D.natDegree)
    (hvan : ∀ n, d ≤ n → AQ (chiResC D) n = 0) (hd1 : 1 ≤ d) :
    Lser D d * Pser (RPoly D d).roots
      = PowerSeries.C ((RPoly D d).roots.card : ℂ) * Lser D d
        - PowerSeries.X * (d⁄dX (Lser D d)) := by
  have hP := Pser_roots_eq_gen hpos hvan hd1
  have hB := Lser_mul_Bser_gen hpos hvan
  rw [hP]
  calc Lser D d * (PowerSeries.C ((RPoly D d).roots.card : ℂ) - PowerSeries.X * Bser D)
      = PowerSeries.C ((RPoly D d).roots.card : ℂ) * Lser D d
        - PowerSeries.X * (Lser D d * Bser D) := by ring
    _ = PowerSeries.C ((RPoly D d).roots.card : ℂ) * Lser D d
        - PowerSeries.X * (d⁄dX (Lser D d)) := by rw [hB]

/-- **幂和对齐（消失性版本）**：扩张域 `L_K` 与基域上的 `∏_α (1 − α^N u)` 有相同的幂和。 -/
theorem Pser_map_pow_eq_Pser_roots_gen (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra F K] [CharP K p] {N : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card F ^ N)
    (hp2 : p ≠ 2) {D : F[X]} {d : ℕ} (hD : D.Monic) (hd : D.natDegree = d)
    (hvan : ∀ n, d ≤ n → AQ (chiResC D) n = 0)
    (hvanK : ∀ n, d ≤ n → AQ (chiResC (D.map (algebraMap F K))) n = 0)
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
    have hDKdeg : (D.map (algebraMap F K)).natDegree = d := by
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap F K) (by
        rw [Polynomial.Monic.leadingCoeff hD]; simp), hd]
    have hzero : 0 < D.natDegree := by rw [hd]; omega
    have h1 : ((RPoly D d).roots.map fun a => a ^ (N * j)).sum = -BQ (chiResC D) (N * j) := by
      have h := sum_pow_roots_gen hzero hvan hd1 (N * j - 1)
      rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N * j)))] at h
    have h2 : ((RPoly (D.map (algebraMap F K)) d).roots.map fun a => a ^ j).sum
        = -BQ (chiResC (D.map (algebraMap F K))) j := by
      have h := sum_pow_roots_gen (by rw [hDKdeg]; omega) hvanK hd1 (j - 1)
      rwa [Nat.sub_add_cancel hj] at h
    rw [h1, h2, BQ_tower_eq_gen K hcardK (by rw [ringChar.eq F p]; exact hp2) j]

/-! ## 主结果：分裂证书形式 -/

/-- **偶数次首项系数（分裂证书形式）**：`D` 首一、`deg D = d = 2g+2`，在常域扩张
`K`（`#K = q^N`）上分裂为互异线性因子，则 `‖A_{d−1}‖ = q^g`。 -/
theorem AQ_abs_of_split_extension_even (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra F K] [CharP K p] {N : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card F ^ N)
    {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic) (hd : D.natDegree = d)
    (hdg : d = 2 * g + 2)
    (hvan : ∀ n, d ≤ n → AQ (chiResC D) n = 0)
    (hvanK : ∀ n, d ≤ n → AQ (chiResC (D.map (algebraMap F K))) n = 0)
    {a : Fin d → K} (ha : Function.Injective a)
    (hDmap : D.map (algebraMap F K) = ∏ i, (Polynomial.X - Polynomial.C (a i))) :
    ‖AQ (chiResC D) (d - 1)‖ = (Fintype.card F : ℝ) ^ g := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd0 : 0 < d := by omega
  set DK : K[X] := D.map (algebraMap F K) with hDK
  have hDKmonic : DK.Monic := hD.map (algebraMap F K)
  have hDKdeg : DK.natDegree = d := by
    rw [hDK, Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap F K) (by
      rw [Polynomial.Monic.leadingCoeff hD]; simp)]
    exact hd
  have hpos : 0 < D.natDegree := by rw [hd]; omega
  have hposK : 0 < DK.natDegree := by rw [hDKdeg]; omega
  -- 幂和一致
  set sN : Multiset ℂ := (RPoly D d).roots.map fun a => a ^ N with hsN
  have hsNcard : sN.card = d - 1 := by rw [hsN, Multiset.card_map, card_roots_RPoly hd1]
  have hP : Pser sN = Pser (RPoly DK d).roots :=
    Pser_map_pow_eq_Pser_roots_gen K hcardK hp2 hD hd hvan hvanK hd1
  have hid₁ : Lprod sN * Pser sN
      = PowerSeries.C (sN.card : ℂ) * Lprod sN
        - PowerSeries.X * (d⁄dX (Lprod sN)) :=
    Lprod_mul_Pser sN
  have hid₂ : Lser DK d * Pser sN
      = PowerSeries.C (sN.card : ℂ) * Lser DK d
        - PowerSeries.X * (d⁄dX (Lser DK d)) := by
    rw [hP, hsN, Multiset.card_map, card_roots_RPoly hd1,
      ← card_roots_RPoly (D := DK) hd1]
    exact Lser_mul_Pser_roots_gen hposK hvanK hd1
  have h0₁ : PowerSeries.coeff 0 (Lprod sN) = 1 := coeff_zero_Lprod _
  have h0₂ : PowerSeries.coeff 0 (Lser DK d) = 1 := by
    rw [Lser, Polynomial.coeff_coe, coeff_LPoly, if_pos (by omega), AQ_zero_gen (chiResC_one DK)]
  have hp0 : PowerSeries.coeff 0 (Pser sN) = (sN.card : ℂ) := coeff_zero_Pser _
  have hLN : Lprod sN = Lser DK d := eq_of_mul_P_eq h0₁ h0₂ hp0 hid₁ hid₂
  -- 比较 `u^{d−1}` 的系数
  have hcoef : (sN.map fun a => -a).prod = AQ (chiResC DK) (d - 1) := by
    have h := congrArg (PowerSeries.coeff sN.card) hLN
    rw [coeff_top_Lprod_gen, hsNcard, coeff_Lser_gen hvanK] at h
    exact h
  -- 符号：`d − 1 = 2g + 1` 为奇数
  have hsign : ((-1 : ℂ) ^ sN.card) = -1 := by
    rw [hsNcard, show d - 1 = 2 * g + 1 from by omega]
    exact Odd.neg_one_pow ⟨g, by ring⟩
  have hsign2 : ((-1 : ℂ) ^ (d - 1)) = -1 := by
    rw [show d - 1 = 2 * g + 1 from by omega]
    exact Odd.neg_one_pow ⟨g, by ring⟩
  have htop : (sN.map fun a => -a).prod
      = -((-1 : ℂ) ^ N) * (AQ (chiResC D) (d - 1)) ^ N := by
    rw [Multiset.prod_map_neg, hsign, hsN, prod_map_pow', roots_prod_eq hd1, hsign2]
    ring
  -- 分裂情形
  obtain ⟨ψ, hψ⟩ := exists_addChar_ne_one K
  have hsplit : ‖AQ (chiResC DK) (d - 1)‖ = (Fintype.card K : ℝ) ^ g := by
    have hkK : ringChar K ≠ 2 := by
      rw [← Algebra.ringChar_eq F K, ringChar.eq F p]
      exact hp2
    rw [hDmap]
    exact AQ_split_abs_even hdg ha hψ hkK
  -- 取模长：`‖A_{d−1}‖^N = ‖A^{(K)}_{d−1}‖`
  have hnorm_aux : ‖-((-1 : ℂ) ^ N) * (AQ (chiResC D) (d - 1)) ^ N‖
      = ‖AQ (chiResC D) (d - 1)‖ ^ N := by
    rw [norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have hpow : ‖AQ (chiResC D) (d - 1)‖ ^ N = ‖AQ (chiResC DK) (d - 1)‖ := by
    rw [← hcoef, htop, hnorm_aux]
  have hKreal : (Fintype.card K : ℝ) = (Fintype.card F : ℝ) ^ N := by
    rw [hcardK, Nat.cast_pow]
  have hnorm : ‖AQ (chiResC D) (d - 1)‖ ^ N = ((Fintype.card F : ℝ) ^ g) ^ N := by
    rw [hpow, hsplit, hKreal, ← pow_mul, ← pow_mul, Nat.mul_comm g N]
  have hN : N ≠ 0 := NeZero.ne N
  refine le_antisymm ?_ ?_
  · rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hN, hnorm]
  · rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) hN, hnorm]

/-! ## 平方自由情形 -/

/-- **偶数次首项系数（无条件，平方自由情形）**：`D` 首一、平方自由、
`deg D = 2g+2`，则 `‖A_{2g+1}‖ = q^g`。 -/
theorem norm_AQ_leading_of_squarefree_even {D : F[X]} {d g : ℕ}
    (hp2 : p ≠ 2) (hD : D.Monic) (hd : D.natDegree = d) (hdg : d = 2 * g + 2)
    (hsf : Squarefree D) :
    ‖AQ (chiResC D) (d - 1)‖ = (Fintype.card F : ℝ) ^ g := by
  classical
  have hd0 : 0 < d := by omega
  have hev : Even d := ⟨g + 1, by omega⟩
  have hk : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    exact hp2
  -- 基域上的消失性（见证元）
  obtain ⟨u, -, hcop, hchi⟩ := exists_witness_etaQ hev hD hd hd0 hsf hk
  have hvan : ∀ n, d ≤ n → AQ (chiResC D) n = 0 :=
    fun n hn => AQ_chiResC_eq_zero_of_witness hev hD hd hd0 hcop hchi hn
  -- 分裂域
  haveI : Fintype (Polynomial.SplittingField D) := Fintype.ofFinite _
  haveI : DecidableEq (Polynomial.SplittingField D) := Classical.decEq _
  set K := Polynomial.SplittingField D with hK
  set N : ℕ := Module.finrank F K with hN
  haveI : NeZero N := ⟨Module.finrank_pos.ne'⟩
  have hcardK : Fintype.card K = Fintype.card F ^ N := Module.card_eq_pow_finrank
  have hdegK : (D.map (algebraMap F K)).natDegree = d := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap F K) (by
      rw [Polynomial.Monic.leadingCoeff hD]; simp)]
    exact hd
  -- 分裂域上的消失性（平方自由 ⇒ 可分 ⇒ 仍平方自由）
  have hsepF : D.Separable := PerfectField.separable_iff_squarefree.mpr hsf
  have hsep : (D.map (algebraMap F K)).Separable := by
    rwa [Polynomial.separable_map]
  have hsfK : Squarefree (D.map (algebraMap F K)) :=
    PerfectField.separable_iff_squarefree.mp hsep
  have hkK : ringChar K ≠ 2 := by
    rw [← Algebra.ringChar_eq F K]
    exact hk
  have hvanK : ∀ n, d ≤ n → AQ (chiResC (D.map (algebraMap F K))) n = 0 := by
    intro n hn
    obtain ⟨u', -, hcop', hchi'⟩ :=
      exists_witness_etaQ hev (hD.map (algebraMap F K)) hdegK hd0 hsfK hkK
    exact AQ_chiResC_eq_zero_of_witness hev (hD.map (algebraMap F K)) hdegK hd0
      hcop' hchi' hn
  -- 分裂 + 可分 ⇒ 根互异，枚举为 `a : Fin d → K`
  have hsplits : (D.map (algebraMap F K)).Splits := Polynomial.SplittingField.splits D
  have hnodup : (D.map (algebraMap F K)).roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : (D.map (algebraMap F K)).roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, hdegK]
  set s : Multiset K := (D.map (algebraMap F K)).roots with hs
  have hscard : s.card = d := by rw [hs, hcard]
  set t : Finset K := s.toFinset with ht
  have htval : t.val = s := by rw [ht, Multiset.toFinset_val, hnodup.dedup]
  have htcard : t.card = d := by
    have : t.card = s.card := congrArg Multiset.card htval
    rw [this, hscard]
  let e : t ≃ Fin d := Fintype.equivFinOfCardEq (α := t) (by rw [Fintype.card_coe, htcard])
  let a : Fin d → K := fun i => (e.symm i).1
  have ha : Function.Injective a := by
    intro i j hij
    have h1 : e.symm i = e.symm j := Subtype.ext hij
    exact e.symm.injective h1
  have hprod : D.map (algebraMap F K) = (s.map fun x => Polynomial.X - Polynomial.C x).prod := by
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
      show ((e.symm (e ⟨x, hx⟩) : ↥t) : K) = x
      rw [Equiv.symm_apply_apply]
    · intro i _
      rfl
  have hDmap : D.map (algebraMap F K) = ∏ i, (Polynomial.X - Polynomial.C (a i)) := by
    rw [hprod, htoFinset, ← hbij]
  exact AQ_abs_of_split_extension_even K hcardK hp2 hD hd hdg hvan hvanK ha hDmap

end FormalDerivativeRiemann
