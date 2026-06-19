import FormalDerivativeElementary.PrimeMultiplicity
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# 正特征 Dedekind 整环的理想范数除数和

设 `R` 是特征为素数 `p` 的 Dedekind 整环，且非零理想均有有限商。
每个非零真理想 `I` 的商非平凡，故 `1` 的加法阶 `p` 整除 `|R/I| = NI`。
于是模 `p` 的因子和只剩单位理想 `⊤` 的贡献 `1`。
-/

namespace FormalDerivativeSylvester

open IsDedekindDomain Ideal

noncomputable section

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  [Ring.HasFiniteQuotients R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- 非零真理想的商非平凡。 -/
theorem quotient_nontrivial_of_ne_top {I : Ideal R} (hI : I ≠ ⊤) :
    Nontrivial (R ⧸ I) := by
  have h10 : (1 : R ⧸ I) ≠ 0 := by
    intro h
    have hmem : (1 : R) ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa using h
    exact hI ((Ideal.eq_top_iff_one (I := I)).mpr hmem)
  exact ⟨⟨1, 0, h10⟩⟩

/-- 商中 `1` 的加法阶为 `p`。 -/
theorem addOrderOf_one_quotient {I : Ideal R} (hI : I ≠ ⊤)
    [NeZero p] : addOrderOf (1 : R ⧸ I) = p := by
  haveI : Nontrivial (R ⧸ I) := quotient_nontrivial_of_ne_top hI
  apply addOrderOf_eq_prime
  · have hpR : (p : R) = 0 := CharP.cast_eq_zero R p
    have hpQ : (p : R ⧸ I) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk I), hpR, map_zero]
    have hsmul : p • (1 : R ⧸ I) = (p : R ⧸ I) := by
      simpa using (Nat.smul_one_eq_cast (R := R ⧸ I) p)
    rw [hsmul, hpQ]
  · exact one_ne_zero

/-- 每个非零真理想的绝对范数被 `p` 整除。 -/
theorem prime_dvd_absNorm_of_ne_top {I : Ideal R} (hI0 : I ≠ ⊥) (hI : I ≠ ⊤) :
    p ∣ Ideal.absNorm I := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI : Finite (R ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI0
  haveI : Fintype (R ⧸ I) := Fintype.ofFinite (R ⧸ I)
  have horder := addOrderOf_one_quotient p hI
  have hdvd : addOrderOf (1 : R ⧸ I) ∣ Fintype.card (R ⧸ I) :=
    addOrderOf_dvd_card
  rw [horder] at hdvd
  rw [Ideal.absNorm_of_ne_bot hI0]
  change p ∣ Nat.card (R ⧸ I)
  rw [Nat.card_eq_fintype_card]
  exact hdvd

/-- 非零理想的除数类型有限，包含零理想的排除由调用者负责。 -/
noncomputable def idealDivisorFintype (I : Ideal R) (hI : I ≠ ⊥) :
    Fintype {J : Ideal R // J ∣ I} :=
  UniqueFactorizationMonoid.fintypeSubtypeDvd I hI

/-- 理想范数除数和：遍历 `J ∣ I` 的 `NJ`，使用自然数加法。 -/
noncomputable def idealNormDivisorSum (I : Ideal R) (hI : I ≠ ⊥) : ℕ :=
  letI := idealDivisorFintype (R := R) I hI
  ∑ J : {J : Ideal R // J ∣ I}, Ideal.absNorm J.1

/-- **模 `p` 只剩单位因子。** 对非零 `I`，其全部真因子的范数均为 `0 mod p`，
只有 `J=⊤` 贡献 `1`。 -/
theorem idealNormDivisorSum_modEq_one {I : Ideal R} (hI0 : I ≠ ⊥) (hI : I ≠ ⊤) :
    idealNormDivisorSum I hI0 ≡ 1 [MOD p] := by
  letI := idealDivisorFintype (R := R) I hI0
  have htop : (⊤ : Ideal R) ∣ I := ⟨I, by simp⟩
  let oneD : {J : Ideal R // J ∣ I} := ⟨⊤, htop⟩
  have hterm : ∀ J : {J : Ideal R // J ∣ I}, J ≠ oneD → p ∣ Ideal.absNorm J.1 := by
    intro J hJne
    apply prime_dvd_absNorm_of_ne_top p (R := R)
    · intro hJ0
      have hdvd : (0 : Ideal R) ∣ I := by simpa [hJ0] using J.2
      exact hI0 (zero_dvd_iff.mp hdvd)
    · intro hJtop
      apply hJne
      apply Subtype.ext
      exact hJtop
  have hcast : ((idealNormDivisorSum I hI0 : ℕ) : ZMod p) = 1 := by
    unfold idealNormDivisorSum
    rw [Nat.cast_sum]
    rw [Finset.sum_eq_single oneD]
    · simp [oneD]
    · intro J _ hJ
      exact (ZMod.natCast_eq_zero_iff _ p).mpr (hterm J hJ)
    · intro hnot
      exact (hnot (Finset.mem_univ oneD)).elim
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using hcast)

/-- **任意正特征下的范数版排除。** 若 `Σ(I)=2 NI`，左边模 `p` 为一，
而 `p∣NI` 使右边模 `p` 为零。 -/
theorem no_normPerfect_ideal (p : ℕ) [Fact p.Prime] [CharP R p]
    (I : Ideal R) (hI0 : I ≠ ⊥) (hI : I ≠ ⊤)
    (hperfect : idealNormDivisorSum I hI0 = 2 * Ideal.absNorm I) : False := by
  have hsum : ((idealNormDivisorSum I hI0 : ℕ) : ZMod p) = 1 := by
    have h := idealNormDivisorSum_modEq_one (R := R) p hI0 hI
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hN : ((Ideal.absNorm I : ℕ) : ZMod p) = 0 := by
    exact (ZMod.natCast_eq_zero_iff _ p).mpr
      (prime_dvd_absNorm_of_ne_top p hI0 hI)
  have hzero : ((idealNormDivisorSum I hI0 : ℕ) : ZMod p) = 0 := by
    rw [hperfect]
    push_cast
    rw [hN, mul_zero]
  exact zero_ne_one (hzero.symm.trans hsum)

/-- **正特征范数版不存在完全理想。** `p=2` 是任意正特征定理的特例。 -/
theorem no_normPerfect_ideal_char_two [CharP R 2]
    (I : Ideal R) (hI0 : I ≠ ⊥) (hI : I ≠ ⊤)
    (hperfect : idealNormDivisorSum I hI0 = 2 * Ideal.absNorm I) : False := by
  have hmod := idealNormDivisorSum_modEq_one 2 hI0 hI
  have hcast : ((idealNormDivisorSum I hI0 : ℕ) : ZMod 2) = 1 := by
    have h := idealNormDivisorSum_modEq_one (R := R) 2 hI0 hI
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hzero : ((idealNormDivisorSum I hI0 : ℕ) : ZMod 2) = 0 := by
    rw [hperfect]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
    rw [h2, zero_mul]
  exact zero_ne_one (hzero.symm.trans hcast)

end

end FormalDerivativeSylvester
