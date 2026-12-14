import FormalDerivativeParity.Problems.OccurrenceGap
import FormalDerivativeParity.Problems.F2RationalReading

/-! # An exact occurrence-weighted reading of the binary Goldbach space -/

namespace FormalDerivativeParity.OccurrenceGap

open Polynomial F2Leading
open scoped Classical
noncomputable section

local notation "R" => (ZMod 2)[X]

variable {layer : ℕ → Finset R} {H P : R} {m : ℕ}

def total (layer : ℕ → Finset R) (H : R) (m : ℕ) (u v : ℤ) : ℤ :=
  ∑ P ∈ layer m, if IsCoprime P H then pair P (P + H) u v else 0

private theorem true_pair_coprime (ip : Irreducible P) (iq : Irreducible (P + H))
    (lt : P.natDegree < (P + H).natDegree) : IsCoprime P H := by
  apply ip.coprime_iff_not_dvd.mpr
  intro d
  obtain ⟨B, e⟩ := dvd_add (dvd_refl P) d
  have hu : IsUnit B := (iq.isUnit_or_isUnit e).resolve_left ip.not_isUnit
  rw [e, natDegree_mul ip.ne_zero hu.ne_zero] at lt
  exact not_isUnit_of_natDegree_pos B (by omega) hu

theorem total_eq_count (hl : IsMonicLayer layer) (hH : H.Monic)
    (dH : H.natDegree = m + 1) (hm : 1 ≤ m) (u v : ℤ) :
    total layer H m u v =
      -2 * (m : ℤ) * (m + 1) * (shortPairs layer (m + 1) H).card := by
  let c : ℤ := -2 * (m : ℤ) * (m + 1)
  calc
    _ = ∑ _P ∈ shortPairs layer (m + 1) H, c := by
      unfold total shortPairs
      rw [Nat.add_sub_cancel, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro P hp
      obtain ⟨mp, dp⟩ := hl.mp hp
      have lt : P.natDegree < H.natDegree := by omega
      have dq := natDegree_add_eq_right_of_natDegree_lt lt
      have mq : (P + H).Monic := hH.add_of_right (by
        rw [degree_eq_natDegree mp.ne_zero, degree_eq_natDegree hH.ne_zero]
        exact_mod_cast lt)
      have mem : P + H ∈ layer (m + 1) := hl.mpr ⟨mq, dq.trans dH⟩
      rw [pair_eq mp mq (by omega) (by omega)]
      by_cases both : Irreducible P ∧ Irreducible (P + H)
      · have cop := true_pair_coprime both.1 both.2 (by omega)
        simp [both.1, both.2, mem, cop, dp, dq, dH, c]
      · simp [mem, both]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem total_eq_dimension (hl : IsMonicLayer layer) (hH : H.Monic)
    (dH : H.natDegree = m + 1) (hm : 1 ≤ m) (ha : GoldbachLocallyAdmissible H)
    (u v : ℤ) :
    total layer H m u v = -2 * (m : ℤ) * (m + 1) *
      ((Module.finrank (RatFunc (ZMod 2)) (F2Rational.readings H m) - 1 : ℕ) : ℤ) := by
  rw [total_eq_count hl hH dH hm, F2Rational.finrank_readings hH dH hm ha,
    Nat.add_sub_cancel_left, ← Nat.card_congr (switchEndpoint hl H m),
    Nat.card_eq_fintype_card, Fintype.card_coe]

theorem negative_iff (hl : IsMonicLayer layer) (hH : H.Monic)
    (dH : H.natDegree = m + 1) (hm : 1 ≤ m) (ha : GoldbachLocallyAdmissible H)
    (u v : ℤ) :
    total layer H m u v < 0 ↔ HasGoldbachAtDegree H m := by
  rw [total_eq_dimension hl hH dH hm ha, F2Rational.hasGoldbach_iff_extra hH dH hm ha]
  have hneg : -2 * (m : ℤ) * (m + 1) < 0 := by
    have : (0 : ℤ) < m := by omega
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by decide) this) (by omega)
  rw [mul_neg_iff]
  omega

end

end FormalDerivativeParity.OccurrenceGap
