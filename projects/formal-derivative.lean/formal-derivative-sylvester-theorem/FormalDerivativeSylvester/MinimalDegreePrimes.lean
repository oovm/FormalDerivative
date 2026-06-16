import FormalDerivativeSylvester.PrimeSupport
import Mathlib.Data.Finset.Image

/-!
# 最小次数互异素因子的个数为偶数

从完全性中删去 `F` 自身，得到所有真首一因子之和为零。设 `d` 是 `F` 的最小次数
素因子的次数。在次数 `F.natDegree - d` 上，只有补因子为某个最小度素数的项仍有
非零首项系数。这些项与最小度互异素因子一一对应，故其个数在 `𝔽₂` 中为零。

这里数的是**互异素因子**，不是规范因子表的总长度，也不是指数之和。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid Multiset

noncomputable section

variable {F : F2Poly}

/-- 非常数首一多项式确有规范素因子。 -/
theorem exists_mem_normalizedFactors_of_natDegree_ne_zero
    (hF0 : F ≠ 0) (hFM : F.Monic) (hnc : F.natDegree ≠ 0) :
    ∃ P, P ∈ normalizedFactors F := by
  apply exists_mem_normalizedFactors hF0
  intro hunit
  exact hnc (hFM.eq_one_of_isUnit hunit |>.symm ▸ natDegree_one)

/-- 最小次数素因子的次数，定义为规范因子次数集合的下确界。 -/
noncomputable def minPrimeDegree (F : F2Poly) : ℕ :=
  sInf {d : ℕ | ∃ P ∈ normalizedFactors F, P.natDegree = d}

theorem minPrimeDegree_le_of_mem (hF0 : F ≠ 0) {P : F2Poly}
    (hP : P ∈ normalizedFactors F) : minPrimeDegree F ≤ P.natDegree :=
  Nat.sInf_le ⟨P, hP, rfl⟩

theorem exists_minimalDegreePrime
    (hF0 : F ≠ 0) (hFM : F.Monic) (hnc : F.natDegree ≠ 0) :
    ∃ P, P ∈ normalizedFactors F ∧ P.natDegree = minPrimeDegree F := by
  obtain ⟨P0, hP0⟩ := exists_mem_normalizedFactors_of_natDegree_ne_zero hF0 hFM hnc
  have hne : {d : ℕ | ∃ P ∈ normalizedFactors F, P.natDegree = d}.Nonempty :=
    ⟨P0.natDegree, P0, hP0, rfl⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨P, hP, hPd⟩ := hmem
  exact ⟨P, hP, hPd⟩

theorem irreducible_of_mem_normalizedFactors (hF0 : F ≠ 0) {P : F2Poly}
    (hP : P ∈ normalizedFactors F) : Irreducible P :=
  (Polynomial.mem_normalizedFactors_iff hF0).mp hP |>.1

theorem monic_of_mem_normalizedFactors (hF0 : F ≠ 0) {P : F2Poly}
    (hP : P ∈ normalizedFactors F) : P.Monic :=
  (Polynomial.mem_normalizedFactors_iff hF0).mp hP |>.2.1

/-- 最小度素因子不可约，因而其次数为正。 -/
theorem minPrimeDegree_pos
    (hF0 : F ≠ 0) (hFM : F.Monic) (hnc : F.natDegree ≠ 0) :
    0 < minPrimeDegree F := by
  obtain ⟨P, hP, hdeg⟩ := exists_minimalDegreePrime hF0 hFM hnc
  rw [← hdeg]
  by_contra hzero
  have hPdeg : P.natDegree = 0 := Nat.eq_zero_of_not_pos hzero
  have hP1 : P = 1 := (monic_of_mem_normalizedFactors hF0 hP).natDegree_eq_zero.mp hPdeg
  exact (irreducible_of_mem_normalizedFactors hF0 hP).not_isUnit (hP1 ▸ isUnit_one)

/-- 若 `E ∣ F` 且 `E` 非常数，则 `E` 有一个次数至少为 `minPrimeDegree F` 的素因子，
从而 `minPrimeDegree F ≤ E.natDegree`。 -/
theorem minPrimeDegree_le_natDegree_of_dvd
    (hF0 : F ≠ 0) {E : F2Poly} (hE0 : E ≠ 0)
    (hEdvd : E ∣ F) (hEnc : E.natDegree ≠ 0) : minPrimeDegree F ≤ E.natDegree := by
  obtain ⟨Q, hQirr, hQdvd⟩ :=
    exists_irreducible_of_natDegree_pos (Nat.pos_of_ne_zero hEnc)
  obtain ⟨Q', hQ'mem, hQassoc⟩ :=
    exists_mem_normalizedFactors_of_dvd hF0 hQirr (dvd_trans hQdvd hEdvd)
  have hQdvdE : Q' ∣ E :=
    (Associated.dvd_iff_dvd_left hQassoc).mp hQdvd
  have hQdeg : Q'.natDegree ≤ E.natDegree := natDegree_le_of_dvd hQdvdE hE0
  exact (minPrimeDegree_le_of_mem hF0 hQ'mem).trans hQdeg

/-- 最小度互异素因子组成的有限集合。 -/
noncomputable def minimalDegreePrimes (F : F2Poly) : Finset F2Poly :=
  (normalizedFactors F).toFinset.filter fun P => P.natDegree = minPrimeDegree F

theorem mem_minimalDegreePrimes {P : F2Poly} :
    P ∈ minimalDegreePrimes F ↔ P ∈ normalizedFactors F ∧ P.natDegree = minPrimeDegree F := by
  simp [minimalDegreePrimes]

theorem minimalDegreePrimes_nonempty
    (hF0 : F ≠ 0) (hFM : F.Monic) (hnc : F.natDegree ≠ 0) :
    (minimalDegreePrimes F).Nonempty := by
  obtain ⟨P, hP, hdeg⟩ := exists_minimalDegreePrime hF0 hFM hnc
  exact ⟨P, mem_minimalDegreePrimes.mpr ⟨hP, hdeg⟩⟩

/-- 从因子类型中删去 `F` 自身。 -/
noncomputable def properDivisors (F : F2Poly) (hF0 : F ≠ 0) (hFM : F.Monic) :
    Finset (MonicDivisor F) :=
  letI := monicDivisorFintype F hF0
  Finset.univ.erase ⟨F, hFM, dvd_refl F⟩

/-- 最高可能次数的真因子，其补因子是最小度素数。 -/
theorem exists_minimalPrime_mul_eq_of_proper_top
    (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (D : MonicDivisor F) (hDproper : D ∈ properDivisors F hF0 hPerfect.monic)
    (hDdeg : D.1.natDegree = F.natDegree - minPrimeDegree F) :
    ∃ P : F2Poly, P ∈ minimalDegreePrimes F ∧ D.1 * P = F := by
  have hFM := hPerfect.monic
  have hnc := hPerfect.nonconstant
  obtain ⟨P0, hP0mem, hP0deg⟩ := exists_minimalDegreePrime hF0 hFM hnc
  have hP0dvd : P0 ∣ F := dvd_of_mem_normalizedFactors hP0mem
  have hdF : minPrimeDegree F ≤ F.natDegree := by
    rw [← hP0deg]
    exact natDegree_le_of_dvd hP0dvd hF0
  let E := F / D.1
  have hDE : D.1 * E = F := EuclideanDomain.mul_div_cancel' D.2.1.ne_zero D.2.2
  have hE0 : E ≠ 0 := by
    intro hE
    rw [hE, mul_zero] at hDE
    exact hF0 hDE.symm
  have hmul := congrArg natDegree hDE
  rw [natDegree_mul D.2.1.ne_zero hE0] at hmul
  have hEdeg : E.natDegree = minPrimeDegree F := by omega
  have hEnc : E.natDegree ≠ 0 := by
    have hminpos := minPrimeDegree_pos hF0 hFM hnc
    omega
  have hEdvd : E ∣ F := ⟨D.1, by rw [mul_comm]; exact hDE.symm⟩
  have hmin := minPrimeDegree_le_natDegree_of_dvd hF0 hE0 hEdvd hEnc
  obtain ⟨Q0, hQ0irr, hQ0dvdE⟩ :=
    exists_irreducible_of_natDegree_pos (Nat.pos_of_ne_zero hEnc)
  obtain ⟨Q, hQmem, hQ0assocQ⟩ :=
    exists_mem_normalizedFactors_of_dvd hF0 hQ0irr (dvd_trans hQ0dvdE hEdvd)
  have hQdvdE : Q ∣ E := (Associated.dvd_iff_dvd_left hQ0assocQ).mp hQ0dvdE
  have hQleE := natDegree_le_of_dvd hQdvdE hE0
  have hQmin := minPrimeDegree_le_of_mem hF0 hQmem
  have hQdeg : Q.natDegree = minPrimeDegree F := by omega
  have hEassoc : Associated Q E :=
    associated_of_dvd_of_natDegree_le hQdvdE hE0 (by rw [hEdeg, hQdeg])
  have hEM : E.Monic := D.2.1.of_mul_monic_left (by rw [hDE]; exact hFM)
  have hQM : Q.Monic := (Polynomial.mem_normalizedFactors_iff hF0).mp hQmem |>.2.1
  have hEQ : E = Q := eq_of_monic_of_associated hEM hQM hEassoc.symm
  refine ⟨Q, mem_minimalDegreePrimes.mpr ⟨hQmem, hQdeg⟩, ?_⟩
  rw [← hEQ]
  exact hDE

/-- 真因子的补因子非常数，故其次数至少为最小素因子次数。 -/
theorem natDegree_le_sub_minPrimeDegree_of_proper
    (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (D : MonicDivisor F) (hDproper : D ∈ properDivisors F hF0 hPerfect.monic) :
    D.1.natDegree ≤ F.natDegree - minPrimeDegree F := by
  have hFM := hPerfect.monic
  have hnc := hPerfect.nonconstant
  obtain ⟨P0, hP0mem, hP0deg⟩ := exists_minimalDegreePrime hF0 hFM hnc
  have hdF : minPrimeDegree F ≤ F.natDegree := by
    rw [← hP0deg]
    exact natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hP0mem) hF0
  let E := F / D.1
  have hDE : D.1 * E = F := EuclideanDomain.mul_div_cancel' D.2.1.ne_zero D.2.2
  have hE0 : E ≠ 0 := by
    intro hE
    rw [hE, mul_zero] at hDE
    exact hF0 hDE.symm
  have hEnc : E.natDegree ≠ 0 := by
    intro hEdeg0
    have hE1 : E = 1 := (D.2.1.of_mul_monic_left (by rw [hDE]; exact hFM)).natDegree_eq_zero.mp
      hEdeg0
    have hDF : D.1 = F := by
      calc
        D.1 = D.1 * E := by rw [hE1, mul_one]
        _ = F := hDE
    have hDtop : D = ⟨F, hFM, dvd_refl F⟩ := Subtype.ext hDF
    exact (Finset.mem_erase.mp hDproper).1 hDtop
  have hEdvd : E ∣ F := ⟨D.1, by rw [mul_comm]; exact hDE.symm⟩
  have hmin := minPrimeDegree_le_natDegree_of_dvd hF0 hE0 hEdvd hEnc
  have hmul := congrArg natDegree hDE
  rw [natDegree_mul D.2.1.ne_zero hE0] at hmul
  omega

/-- 最高层真因子组成的有限集合。 -/
noncomputable def topProperDivisors
    (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0) :
    Finset (MonicDivisor F) :=
  (properDivisors F hF0 hPerfect.monic).filter fun D =>
    D.1.natDegree = F.natDegree - minPrimeDegree F

/-- 把最高层真因子映到其唯一的最小度补因子。 -/
noncomputable def topComplement
    (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0)
    (D : MonicDivisor F) : F2Poly :=
  F / D.1

theorem topComplement_eq_of_mul_eq {D : MonicDivisor F} {P : F2Poly}
    (hDP : D.1 * P = F) (hD0 : D.1 ≠ 0) (hDdvd : D.1 ∣ F) :
    topComplement hF0 hPerfect D = P := by
  exact (EuclideanDomain.div_eq_iff_eq_mul_of_dvd F D.1 P hD0 hDdvd).mpr hDP.symm

/-- 最高层真因子与最小度互异素因子等势。 -/
theorem card_topProperDivisors_eq_card_minimalDegreePrimes
    (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0) :
    (topProperDivisors hF0 hPerfect).card = (minimalDegreePrimes F).card := by
  classical
  apply Finset.card_bij
    (fun D _ => topComplement hF0 hPerfect D)
  · intro D hD
    have hDproper := (Finset.mem_filter.mp hD).1
    have hDdeg := (Finset.mem_filter.mp hD).2
    obtain ⟨P, hPmem, hDP⟩ :=
      exists_minimalPrime_mul_eq_of_proper_top hF0 hPerfect D hDproper hDdeg
    have hcomp : topComplement hF0 hPerfect D = P :=
      topComplement_eq_of_mul_eq hDP D.2.1.ne_zero D.2.2
    rw [hcomp]
    exact hPmem
  · intro D1 hD1 D2 hD2 heq
    apply Subtype.ext
    have hD1proper := (Finset.mem_filter.mp hD1).1
    have hD1deg := (Finset.mem_filter.mp hD1).2
    have hD2proper := (Finset.mem_filter.mp hD2).1
    have hD2deg := (Finset.mem_filter.mp hD2).2
    obtain ⟨P1, hP1mem, hDP1⟩ :=
      exists_minimalPrime_mul_eq_of_proper_top hF0 hPerfect D1 hD1proper hD1deg
    obtain ⟨P2, hP2mem, hDP2⟩ :=
      exists_minimalPrime_mul_eq_of_proper_top hF0 hPerfect D2 hD2proper hD2deg
    have hP1eq : topComplement hF0 hPerfect D1 = P1 :=
      topComplement_eq_of_mul_eq hDP1 D1.2.1.ne_zero D1.2.2
    have hP2eq : topComplement hF0 hPerfect D2 = P2 :=
      topComplement_eq_of_mul_eq hDP2 D2.2.1.ne_zero D2.2.2
    rw [hP1eq, hP2eq] at heq
    rw [heq] at hDP1
    have hP2norm := mem_minimalDegreePrimes.mp hP2mem |>.1
    have hne : P2 ≠ 0 := (Polynomial.mem_normalizedFactors_iff hF0).mp hP2norm |>.1.ne_zero
    apply mul_right_cancel₀ hne
    exact hDP1.trans hDP2.symm
  · intro P hP
    have hPmem := (mem_minimalDegreePrimes.mp hP).1
    have hPdeg := (mem_minimalDegreePrimes.mp hP).2
    have hPM := (Polynomial.mem_normalizedFactors_iff hF0).mp hPmem |>.2.1
    have hPdvd := dvd_of_mem_normalizedFactors hPmem
    have hdF : minPrimeDegree F ≤ F.natDegree := by
      rw [← hPdeg]
      exact natDegree_le_of_dvd hPdvd hF0
    obtain ⟨D, hDP⟩ := hPdvd
    have hD0 : D ≠ 0 := by
      intro hD
      rw [hD, mul_zero] at hDP
      exact hF0 hDP
    have hDM : D.Monic := by
      apply hPM.of_mul_monic_left
      rw [← hDP]
      exact hPerfect.monic
    let DD : MonicDivisor F := ⟨D, hDM, ⟨P, by rw [mul_comm D P]; exact hDP⟩⟩
    have hDDP : DD.1 * P = F := (mul_comm D P).trans hDP.symm
    have hDproper : DD ∈ properDivisors F hF0 hPerfect.monic := by
      simp only [properDivisors, Finset.mem_erase, Finset.mem_univ, and_true]
      intro htop
      have hDF : D = F := congrArg Subtype.val htop
      have hPF : P * F = F := by
        calc
          P * F = P * D := by rw [← hDF]
          _ = F := hDP.symm
      have hP1 : P = 1 := mul_right_cancel₀ hF0 (hPF.trans (one_mul F).symm)
      exact (Polynomial.mem_normalizedFactors_iff hF0).mp hPmem |>.1.not_isUnit
        (hP1 ▸ isUnit_one)
    have hDdeg : DD.1.natDegree = F.natDegree - minPrimeDegree F := by
      have hmul := congrArg natDegree hDDP
      rw [natDegree_mul hD0 hPM.ne_zero, hPdeg] at hmul
      change D.natDegree = F.natDegree - minPrimeDegree F
      omega
    refine ⟨DD, Finset.mem_filter.mpr ⟨hDproper, hDdeg⟩, ?_⟩
    exact topComplement_eq_of_mul_eq hDDP DD.2.1.ne_zero DD.2.2

/-- 完全性删去 `F` 后，所有真首一因子之和为零。 -/
theorem properDivisorSum_eq_zero
    (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0) :
    ∑ D ∈ properDivisors F hF0 hPerfect.monic, D.1 = 0 := by
  classical
  letI := monicDivisorFintype F hF0
  let top : MonicDivisor F := ⟨F, hPerfect.monic, dvd_refl F⟩
  have htop : top ∈ (Finset.univ : Finset (MonicDivisor F)) := Finset.mem_univ top
  have hsum : monicDivisorSum F hF0 = ∑ D : MonicDivisor F, D.1 := rfl
  have herase := Finset.add_sum_erase (Finset.univ : Finset (MonicDivisor F))
    (fun D : MonicDivisor F => D.1) htop
  have hproper : properDivisors F hF0 hPerfect.monic = (Finset.univ.erase top) := rfl
  rw [hproper]
  have htopval : (top.1 : F2Poly) = F := rfl
  have hfull : F + ∑ D ∈ Finset.univ.erase top, D.1 = F := by
    calc
      F + ∑ D ∈ Finset.univ.erase top, D.1 =
          top.1 + ∑ D ∈ Finset.univ.erase top, D.1 := by rw [htopval]
      _ = ∑ D : MonicDivisor F, D.1 := herase
      _ = monicDivisorSum F hF0 := hsum.symm
      _ = F := hPerfect.perfect
  have hzero : F + ∑ D ∈ Finset.univ.erase top, D.1 = F + 0 := by
    rw [hfull, add_zero]
  exact add_left_cancel hzero

/-- **最小度互异素因子的个数为偶数。** 不计重数，只数规范因子表的 `toFinset`。 -/
theorem even_card_minimalDegreePrimes
    (hF0 : F ≠ 0) (hPerfect : OddPerfectPolynomial F hF0) :
    Even (minimalDegreePrimes F).card := by
  classical
  let k := F.natDegree - minPrimeDegree F
  let proper := properDivisors F hF0 hPerfect.monic
  let top := topProperDivisors hF0 hPerfect
  have hsum := properDivisorSum_eq_zero hF0 hPerfect
  have hcoeffzero : (∑ D ∈ proper, D.1).coeff k = 0 := by
    rw [hsum]
    simp
  have hlow : ∀ D ∈ proper, D ∉ top → D.1.coeff k = 0 := by
    intro D hD hDtop
    have hle := natDegree_le_sub_minPrimeDegree_of_proper hF0 hPerfect D hD
    have hlt : D.1.natDegree < k := by
      by_contra hnotlt
      have hge : k ≤ D.1.natDegree := Nat.le_of_not_gt hnotlt
      have heq : D.1.natDegree = k := le_antisymm hle hge
      have hmem : D ∈ top := by
        exact Finset.mem_filter.mpr ⟨hD, heq⟩
      exact hDtop hmem
    exact coeff_eq_zero_of_natDegree_lt hlt
  have hsumtop : ∑ D ∈ top, D.1.coeff k = ∑ D ∈ proper, D.1.coeff k :=
    Finset.sum_subset (Finset.filter_subset _ _) hlow
  have htopone : ∀ D ∈ top, D.1.coeff k = 1 := by
    intro D hD
    have hDdeg : D.1.natDegree = k := (Finset.mem_filter.mp hD).2
    rw [← hDdeg]
    exact D.2.1.coeff_natDegree
  have hcard : ∑ D ∈ top, D.1.coeff k = (top.card : ZMod 2) := by
    rw [Finset.sum_congr rfl htopone, Finset.sum_const]
    simp
  have hcoeffsum : (∑ D ∈ proper, D.1).coeff k = ∑ D ∈ proper, D.1.coeff k := by
    exact map_sum (lcoeff (ZMod 2) k) (fun D : MonicDivisor F => D.1) proper
  have hcardzero : (top.card : ZMod 2) = 0 := by
    calc
      (top.card : ZMod 2) = ∑ D ∈ top, D.1.coeff k := hcard.symm
      _ = ∑ D ∈ proper, D.1.coeff k := hsumtop
      _ = (∑ D ∈ proper, D.1).coeff k := hcoeffsum.symm
      _ = 0 := hcoeffzero
  have heventop : Even top.card := ZMod.natCast_eq_zero_iff_even.mp hcardzero
  rw [card_topProperDivisors_eq_card_minimalDegreePrimes hF0 hPerfect] at heventop
  exact heventop

end

end FormalDerivativeSylvester
