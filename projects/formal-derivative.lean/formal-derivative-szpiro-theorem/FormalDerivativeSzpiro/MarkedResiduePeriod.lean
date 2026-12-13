import FormalDerivativeSzpiro.MarkedNewDepthMass

/-! Use the actual residue cardinality at each place, including for
elements of the number field that are only locally integral. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def residuePeriod (P : Place K) : ℕ := Ideal.absNorm P.asIdeal - 1

theorem residuePeriod_pos (P : Place K) : 0 < residuePeriod P := by
  have hp : 0 < Ideal.absNorm P.asIdeal :=
    Nat.pos_of_ne_zero fun h => P.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hn : Ideal.absNorm P.asIdeal ≠ 1 := fun h => P.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  unfold residuePeriod
  omega

theorem residuePeriod_unit (P : Place K) : P.valuation K (residuePeriod P : K) = 1 := by
  let v := P.valuation K
  have h0 : Ideal.absNorm P.asIdeal ≠ 0 := fun h => P.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hm := (cast_mem P h0).mpr (Ideal.absNorm_mem P.asIdeal)
  have hv := (depth_pos_iff P (Nat.cast_ne_zero.mpr h0)).mp hm
  rw [residuePeriod,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0),Nat.cast_one,
    v.map_sub_swap,v.map_sub_eq_of_lt_left (by rw [map_one]; exact hv),map_one]

private theorem congruent_powers (P : Place K) {a x : K} (ha : P.valuation K a ≤ 1)
    (hx : P.valuation K x ≤ 1) (h : P.valuation K (a-x) < 1) (n : ℕ) :
    P.valuation K (a^n - x^n) < 1 := by
  let v := P.valuation K
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : v ((a^n-x^n)*a) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ha).trans_lt ih
    have h₂ : v (x^n*(a-x)) < 1 := by
      rw [map_mul,map_pow]
      exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hx)).trans_lt h
    rw [show a^(n+1)-x^(n+1) = (a^n-x^n)*a + x^n*(a-x) by ring]
    exact (v.map_add _ _).trans_lt (max_lt h₁ h₂)

theorem residuePeriod_contact (P : Place K) {x : K} (hx : P.valuation K x = 1) :
    P.valuation K (1-x^residuePeriod P) < 1 := by
  let v := P.valuation K
  obtain ⟨y,hy⟩ := P.exists_valuation_sub_lt_of_integer hx.le 1
  let a := algebraMap (𝓞 K) K y
  change v (a-x) < 1 at hy
  have ha : v a = 1 := (v.map_eq_of_sub_lt (by rw [hx]; exact hy : v (a-x) < v x)).trans hx
  have : P.asIdeal.IsMaximal := P.isPrime.isMaximal P.ne_bot
  let _ := Ideal.Quotient.field P.asIdeal
  have : Finite ((𝓞 K) ⧸ P.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient P.ne_bot
  let _ := Fintype.ofFinite ((𝓞 K) ⧸ P.asIdeal)
  have hn : Ideal.Quotient.mk P.asIdeal y ≠ 0 := by
    intro he
    have h := (P.intValuation_lt_one_iff_mem _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp he)
    rw [← P.valuation_of_algebraMap (K := K)] at h
    exact ha.not_lt h
  have he : Ideal.Quotient.mk P.asIdeal (1-y^residuePeriod P) = 0 := by
    rw [map_sub,map_one,map_pow,residuePeriod,Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card,
      FiniteField.pow_card_sub_one_eq_one _ hn,sub_self]
  have hv := (P.intValuation_lt_one_iff_mem _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp he)
  rw [← P.valuation_of_algebraMap (K := K)] at hv
  change v (algebraMap (𝓞 K) K (1-y^residuePeriod P)) < 1 at hv
  rw [map_sub,map_one,map_pow] at hv
  have hd := congruent_powers P ha.le hx.le hy (residuePeriod P)
  rw [show 1-x^residuePeriod P = (1-a^residuePeriod P)+(a^residuePeriod P-x^residuePeriod P) by ring]
  exact (v.map_add _ _).trans_lt (max_lt hv hd)

end FormalDerivative.Szpiro.FieldProfile.Line
