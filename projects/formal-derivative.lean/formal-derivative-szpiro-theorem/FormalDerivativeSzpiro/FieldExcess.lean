import FormalDerivativeSzpiro.FieldTwist
import FormalDerivativeSzpiro.SpecialFibre

/-! Logarithmic excess at a finite place. Even at primes over 2 and 3
the full pole order appears on both sides of the comparison. -/
namespace FormalDerivative.Szpiro.FieldProfile

open IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K]
abbrev Place (K : Type*) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

noncomputable def weight (P : Place K) : ℝ := Real.log (Ideal.absNorm P.asIdeal)

noncomputable def actual (L : ℝ) (E : WeierstrassCurve K) (P : Place K) : ℝ :=
  ((minDiscOrd P E : ℝ) - L * condExp P E) * weight P

noncomputable def target (L : ℝ) (z : K) (P : Place K) : ℝ :=
  let s := bestShift (raw P z)
  (((pole P z+s : ℤ) : ℝ) - L * orderCharge (pole P z+s) s) * weight P

noncomputable def cost (L : ℝ) (S : Finset (Place K)) (P : Place K) : ℝ :=
  if P ∈ S then (3 * (ord P 12 : ℝ) + 11 + 2*L) * weight P else 0

theorem weight_nonneg (P : Place K) : 0 ≤ weight P := by
  have hp : 0 < Ideal.absNorm P.asIdeal :=
    Nat.pos_of_ne_zero fun h => P.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ Ideal.absNorm P.asIdeal from hp))

theorem twelve_nonneg (P : Place K) : 0 ≤ ord P 12 := by
  have hh : P.valuation K 12 ≤ 1 := by
    simpa only [map_ofNat] using HeightOneSpectrum.valuation_le_one (K := K) P 12
  rw [ord_spec P (by norm_num : (12:K) ≠ 0), WithZero.exp_le_one_iff] at hh
  omega

theorem denominator (P : Place K) {z : K} (hz : z ≠ 0) (hz' : z ≠ 1)
    (E : WeierstrassCurve K) [E.IsElliptic] (he : E.j / 1728 = z) :
    pole P z - 3 * ord P 12 ≤ (minDiscOrd P E : ℤ) ∧
    (minDiscOrd P E : ℤ) ≤ pole P z + 3 * ord P 12 + 11 := by
  obtain ⟨C,hm,hd,_⟩ := realized_local_data P E
  have ht : (C • E).j = E.j := by rw [variableChange_j]
  have hh := elliptic_denominator_window (P.valuation K).valuationSubring (by norm_num)
    (C • E) hm (by rw [ht]; intro h; exact hz (by rw [← he,h,zero_div]))
    (by rw [ht]; intro h; exact hz' (by rw [← he,h]; norm_num))
  dsimp only at hh
  simpa only [place_dvr_valuation, ht, he, hd, WithZero.log_exp, neg_neg, pole, ord] using hh

theorem exceptional_compare (S : Finset (Place K)) (P : Place K) (hp : P ∈ S)
    {z : K} (hz : z ≠ 0) (hz' : z ≠ 1)
    (E : WeierstrassCurve K) [E.IsElliptic] (he : E.j / 1728 = z)
    {L : ℝ} (hL : 6 ≤ L) :
    actual L E P ≤ target L z P + cost L S P ∧
    target L z P ≤ actual L E P + cost L S P := by
  let s := bestShift (raw P z)
  let f := orderCharge (pole P z+s) s
  have hs : 0 ≤ s ∧ s ≤ 11 := by unfold s bestShift; split <;> omega
  have hf : 0 ≤ f ∧ f ≤ 2 := by unfold f orderCharge; split_ifs <;> omega
  obtain ⟨hu,hv⟩ := denominator P hz hz' E he
  have ha : (minDiscOrd P E : ℝ) ≤ ((pole P z+s : ℤ) : ℝ) + 3*(ord P 12 : ℝ) + 11 := by
    exact_mod_cast (show (minDiscOrd P E : ℤ) ≤ pole P z+s + 3*ord P 12 + 11 by omega)
  have hb : ((pole P z+s : ℤ) : ℝ) ≤ (minDiscOrd P E : ℝ) + 3*(ord P 12 : ℝ) + 11 := by
    exact_mod_cast (show pole P z+s ≤ (minDiscOrd P E : ℤ) + 3*ord P 12 + 11 by omega)
  have h0 : 0 ≤ L := by linarith
  have hf0 : (0 : ℝ) ≤ f := by exact_mod_cast hf.1
  have hf2 : (f : ℝ) ≤ 2 := by exact_mod_cast hf.2
  have hg2 : (condExp P E : ℝ) ≤ 2 := by exact_mod_cast condExp_le_two P E
  have h1 := mul_le_mul_of_nonneg_left hf2 h0
  have h2 := mul_le_mul_of_nonneg_left hg2 h0
  have h3 := mul_nonneg h0 hf0
  have h4 : 0 ≤ L*(condExp P E : ℝ) := by positivity
  simp only [actual, target, cost, ite_eq_left hp, ← add_mul]
  constructor <;> apply mul_le_mul_of_nonneg_right _ (weight_nonneg P) <;> linarith

theorem regular_le (P : Place K) (h12 : P.valuation K 12 = 1)
    {z : K} (hz : z ≠ 0) (hz' : z ≠ 1)
    (E : WeierstrassCurve K) [E.IsElliptic] (he : E.j / 1728 = z)
    {L : ℝ} (hL : 6 ≤ L) : actual L E P ≤ target L z P := by
  obtain ⟨r,hr,hlt,heq,hrz⟩ := possible_shift P h12 hz hz' E he
  obtain ⟨hd,hf⟩ := hrz.local_data
  have hn : 0 ≤ pole P z := le_max_left _ _
  obtain ⟨h1,h2⟩ := bestShift_dominates _ _ _ hn hr hlt heq
  let s := bestShift (raw P z)
  let f := orderCharge (pole P z+s) s
  rw [hf] at h1 h2
  have h3 : (f : ℝ) ≤ condExp P E := by exact_mod_cast h1
  have h4 : (minDiscOrd P E : ℝ) - ((pole P z+s : ℤ) : ℝ) ≤
      6 * ((condExp P E : ℝ) - f) := by
    exact_mod_cast (show (minDiscOrd P E : ℤ) - (pole P z+s) ≤
      6*((condExp P E : ℤ) - f) by rw [← hd]; simpa only [add_sub_add_left_eq_sub] using h2)
  have h5 := mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr h3)
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg P)
  change (minDiscOrd P E : ℝ) - L * condExp P E ≤ ((pole P z+s : ℤ) : ℝ) - L*f
  linarith

theorem special_le (S : Finset (Place K))
    (hS : ∀ P : Place K, P ∉ S → P.valuation K 12 = 1)
    (E : WeierstrassCurve K) [E.IsElliptic] (he : E.j / 1728 = 0 ∨ E.j / 1728 = 1)
    {L : ℝ} (hL : 6 ≤ L) (P : Place K) : actual L E P ≤ cost L S P := by
  have hd : (minDiscOrd P E : ℤ) ≤ 3 * ord P 12 + 11 := special_disc_bound_at E he P
  have hl : 0 ≤ L := by linarith
  by_cases hp : P ∈ S
  · have hd' : (minDiscOrd P E : ℝ) ≤ 3 * (ord P 12 : ℝ) + 11 := by exact_mod_cast hd
    have hf : 0 ≤ L * (condExp P E : ℝ) := by positivity
    rw [actual, cost, ite_eq_left hp]
    exact mul_le_mul_of_nonneg_right (by linarith) (weight_nonneg P)
  · have ht : ord P 12 = 0 := by simp [ord, hS P hp]
    have h1 := special_no_mult_at E he P
    have h2 := condExp_le_two P E
    have h0 := condExp_eq_zero_iff P E
    have h6 : (minDiscOrd P E : ℝ) ≤ 6 * condExp P E := by
      exact_mod_cast (show minDiscOrd P E ≤ 6 * condExp P E by omega)
    rw [actual, cost, ite_eq_right hp]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (h6.trans (mul_le_mul_of_nonneg_right hL (by positivity))))
      (weight_nonneg P)

end FormalDerivative.Szpiro.FieldProfile
