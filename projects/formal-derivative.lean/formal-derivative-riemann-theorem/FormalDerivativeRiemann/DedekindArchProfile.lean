import FormalDerivativeRiemann.DedekindPlaceProfiles
import FormalDerivativeRiemann.DedekindIdealDilation

/-! Assemble all infinite places. The initial profile is an actual place,
so neither a Dirac mass nor a fictitious real place is needed. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.InfinitePlace Complex Filter Topology FormalDerivativeElementary
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem product_iterate {f g : ℝ → ℂ} {s a b : ℂ}
    (hf : Measurable f) (hg : Measurable g) (ha : HasMellin f s a) (hb : HasMellin g s b)
    (n : ℕ) : Measurable ((mellinProduct f)^[n] g) ∧
      HasMellin ((mellinProduct f)^[n] g) s (a^n * b) := by
  induction n with
  | zero => simpa using And.intro hg hb
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact ⟨measurable_mellinProduct hf ih.1, hasMellin_product hf ih.1 ha ih.2⟩

noncomputable def signatureProfile : ℕ → ℕ → ℝ → ℂ
  | 0, c => (mellinProduct complexPlaceProfile)^[c-1] complexPlaceProfile
  | r+1, c => (mellinProduct realPlaceProfile)^[r]
      ((mellinProduct complexPlaceProfile)^[c] realPlaceProfile)

theorem signatureProfile_mellin (r c : ℕ) (hn : 0 < r + 2*c) {s : ℂ} (hs : 0 < s.re) :
    Measurable (signatureProfile r c) ∧
    HasMellin (signatureProfile r c) s (Gammaℝ s ^ r * Gammaℂ s ^ c) := by
  have hr := measurable_realPlaceProfile
  have hc := measurable_complexPlaceProfile
  have ha := realPlaceProfile_mellin hs
  have hb := complexPlaceProfile_mellin hs
  cases r with
  | zero =>
    cases c with
    | zero => omega
    | succ c => simpa only [signatureProfile, Nat.add_sub_cancel, pow_zero, one_mul, pow_succ]
        using product_iterate hc hc hb hb c
  | succ r =>
    obtain ⟨hm,ht⟩ := product_iterate hc hr hb ha c
    rw [signatureProfile, pow_succ, mul_assoc, mul_comm (Gammaℝ s) (Gammaℂ s ^ c)]
    exact product_iterate hr hm ha ht r

variable (K : Type*) [Field K] [NumberField K]

noncomputable def archProfile (t : ℝ) : ℂ :=
  signatureProfile (nrRealPlaces K) (nrComplexPlaces K)
    (|(discr K : ℝ)| ^ (-(1:ℝ)/2) * t)

theorem archProfile_mellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin (archProfile K) s (completionFactor K s) := by
  have hn : 0 < nrRealPlaces K + 2 * nrComplexPlaces K := by
    rw [card_add_two_mul_card_eq_rank]
    exact Module.finrank_pos
  have h := (signatureProfile_mellin _ _ hn hs).2
  have hd : 0 < |(discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hp := Real.rpow_pos_of_pos hd (-(1:ℝ)/2)
  refine ⟨(MellinConvergent.comp_mul_left hp).mpr h.1, ?_⟩
  unfold archProfile completionFactor
  rw [mellin_comp_mul_left _ _ hp, h.2, smul_eq_mul, ← cpow_mul_ofReal_nonneg hd.le,
    show (((-(1:ℝ)/2 : ℝ) : ℂ) * -s) = s / 2 by push_cast; ring, mul_assoc]

theorem idealArchProfile_mellin {s : ℂ} (hs : 1 < s.re) :
    mellin (idealDilation K (archProfile K)) s = completedZeta K s := by
  have h := archProfile_mellin K (zero_lt_one.trans hs)
  rw [idealDilation_mellin K hs h.1, h.2, completedZeta, continuedZeta_eq_series K hs, mul_comm]

theorem matches_of_archProfile (P : WeakFEPair ℂ)
    (h : ∀ t : ℝ, 0 < t → P.f t - P.f₀ = idealDilation K (archProfile K) (t ^ P.k)) :
    matchesIdealSeries K P (P.k : ℂ)⁻¹ := by
  apply matches_of_idealDilation K P _ h
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact archProfile_mellin K (lt_trans (by norm_num : (0 : ℝ) < 2) hx)

end FormalDerivativeRiemann.Dedekind
