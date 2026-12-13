import FormalDerivativeSzpiro.MarkedTraceResidue

/-! A uniform size barrier at every place and a congruence on the norm away from two. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem trace_modulus_norm (P : Place K) {x : K} {n : ℕ}
    (h : P.valuation K (x^(2^n : ℕ)+1) < P.valuation K 2) :
    2^(n+1) ≤ Ideal.absNorm P.asIdeal ^ ((ord P 2).toNat+1) := by
  obtain ⟨a,ha⟩ := trace_residue_order P h
  have hI : traceModulus P ≠ ⊥ := pow_ne_zero _ P.ne_bot
  have : Finite ((𝓞 K) ⧸ traceModulus P) := Ring.HasFiniteQuotients.finiteQuotient hI
  rw [← map_pow, ← ha]
  change orderOf a ≤ Ideal.absNorm (traceModulus P)
  rw [Ideal.absNorm_eq_natCard]
  exact orderOf_le_card

theorem trace_odd_divides (P : Place K) {x : K} {n : ℕ} (ho : ord P 2 = 0)
    (h : P.valuation K (x^(2^n : ℕ)+1) < P.valuation K 2) :
    2^(n+1) ∣ Ideal.absNorm P.asIdeal - 1 := by
  have he : traceModulus P = P.asIdeal := by simp [traceModulus,ho]
  have ha := trace_residue_order P h
  rw [he] at ha
  obtain ⟨a,ha⟩ := ha
  have : P.asIdeal.IsMaximal := P.isPrime.isMaximal P.ne_bot
  let _ := Ideal.Quotient.field P.asIdeal
  have : Finite ((𝓞 K) ⧸ P.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient P.ne_bot
  let _ := Fintype.ofFinite ((𝓞 K) ⧸ P.asIdeal)
  have hn : a ≠ 0 := by
    intro hz
    have ht := pow_orderOf_eq_one a
    rw [ha,hz,zero_pow (by positivity : 2^(n+1) ≠ (0:ℕ))] at ht
    exact zero_ne_one ht
  rw [← ha, Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card, orderOf_dvd_iff_pow_eq_one]
  exact FiniteField.pow_card_sub_one_eq_one a hn

end FormalDerivative.Szpiro.FieldProfile.Line
