import FormalDerivativeSzpiro.FieldBound

/-! The ideal-norm statement with the reduction weight, including the
constant in multiplicative form. No global minimal equation is required. -/
namespace FormalDerivative.Szpiro.FieldProfile

open NumberField WeierstrassCurve
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

noncomputable def bad (E : WeierstrassCurve K) [E.IsElliptic] : Finset (Place K) :=
  (finite_bad_places (A := 𝓞 K) E).toFinset

noncomputable def discIdeal (E : WeierstrassCurve K) [E.IsElliptic] : Ideal (𝓞 K) :=
  ∏ P ∈ bad E, P.asIdeal ^ minDiscOrd P E

noncomputable def tameIdeal (E : WeierstrassCurve K) [E.IsElliptic] : Ideal (𝓞 K) :=
  ∏ P ∈ bad E, P.asIdeal ^ condExp P E

private theorem norm_pos (S : Finset (Place K)) (e : Place K → ℕ) :
    0 < (Ideal.absNorm (∏ P ∈ S, P.asIdeal ^ e P) : ℝ) := by
  have h : (∏ P ∈ S, P.asIdeal ^ e P) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun P _ => pow_ne_zero _ P.prime.ne_zero
  exact_mod_cast (Nat.pos_of_ne_zero (fun he => h (Ideal.absNorm_eq_zero_iff.mp he)) :
    0 < Ideal.absNorm (∏ P ∈ S, P.asIdeal ^ e P))

private theorem norm_log (S : Finset (Place K)) (e : Place K → ℕ) :
    Real.log (Ideal.absNorm (∏ P ∈ S, P.asIdeal ^ e P) : ℝ) =
      ∑ P ∈ S, (e P : ℝ) * weight P := by
  rw [map_prod, Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro P _
    rw [map_pow, Nat.cast_pow, Real.log_pow, weight]
  · intro P _
    rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (by
      exact_mod_cast (show Ideal.absNorm P.asIdeal ≠ 0 from
        fun he => P.ne_bot (Ideal.absNorm_eq_zero_iff.mp he)))

theorem curveSum_eq_log_norm (L : ℝ) (E : WeierstrassCurve K) [E.IsElliptic] :
    curveSum L E = Real.log (Ideal.absNorm (discIdeal E) : ℝ) -
      L * Real.log (Ideal.absNorm (tameIdeal E) : ℝ) := by
  have hs : Function.support (actual L E) ⊆ ↑(bad E) := by
    intro P hp
    apply (finite_bad_places (A := 𝓞 K) E).mem_toFinset.mpr
    intro hd
    exact hp (by simp [actual, hd, (condExp_eq_zero_iff P E).mpr hd])
  rw [curveSum, finsum_eq_sum_of_support_subset _ hs, discIdeal, tameIdeal,
    norm_log (bad E) (fun P => minDiscOrd P E), norm_log (bad E) (fun P => condExp P E),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro P _
  unfold actual
  ring

theorem curveSum_le_iff (L : ℝ) (E : WeierstrassCurve K) [E.IsElliptic]
    {C : ℝ} (hc : 0 < C) :
    curveSum L E ≤ Real.log C ↔
      (Ideal.absNorm (discIdeal E) : ℝ) ≤ C * (Ideal.absNorm (tameIdeal E) : ℝ) ^ L := by
  have hd : 0 < (Ideal.absNorm (discIdeal E) : ℝ) :=
    norm_pos (bad E) (fun P => minDiscOrd P E)
  have hf : 0 < (Ideal.absNorm (tameIdeal E) : ℝ) :=
    norm_pos (bad E) (fun P => condExp P E)
  have hp := Real.rpow_pos_of_pos hf L
  rw [← Real.log_le_log_iff hd (mul_pos hc hp), Real.log_mul hc.ne' hp.ne',
    Real.log_rpow hf, curveSum_eq_log_norm, sub_le_iff_le_add]

theorem field_norm_iff_profile (K : Type*) [Field K] [NumberField K] (L : ℝ) (hL : 6 ≤ L) :
    (∃ C : ℝ, 0 < C ∧ ∀ (E : WeierstrassCurve K) [E.IsElliptic],
      (Ideal.absNorm (discIdeal E) : ℝ) ≤ C * (Ideal.absNorm (tameIdeal E) : ℝ) ^ L) ↔
      (∃ B : ℝ, ∀ z : K, z ≠ 0 → z ≠ 1 → profileSum L z ≤ B) := by
  rw [← field_tame_iff_profile K L hL]
  constructor
  · rintro ⟨C,hc,h⟩
    exact ⟨Real.log C,fun E _ => (curveSum_le_iff L E hc).mpr (h E)⟩
  · rintro ⟨B,h⟩
    refine ⟨Real.exp B,Real.exp_pos B,?_⟩
    intro E hE
    exact (curveSum_le_iff L E (Real.exp_pos B)).mp (by rw [Real.log_exp]; exact h E)

end FormalDerivative.Szpiro.FieldProfile
