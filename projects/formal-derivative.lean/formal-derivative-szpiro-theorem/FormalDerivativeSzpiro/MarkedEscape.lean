import FormalDerivativeSzpiro.MarkedNet

/-! Failure at one fixed slope produces a single sequence on which
every prescribed finite exceptional set is eventually avoided. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]
variable [NumberField K]
open Filter

theorem truncated_nonneg (a : Fin 3 → K) : 0 ≤ truncated a := by
  unfold truncated
  exact finsum_nonneg fun P => by split <;> first | exact le_refl _ | exact weight_nonneg P

theorem escaping_sequence {δ : ℝ} (hδ : 0 ≤ δ) (h : ¬ SwitchBound K δ) :
    ∃ t : ℕ → K, (∀ n, t n ≠ 0 ∧ t n+1 ≠ 0) ∧
      Tendsto (fun n => logHeight (jac (t n))) atTop atTop ∧
      ∀ n : ℕ, δ * logHeight (jac (t n)) + (n:ℝ) <
        logHeight (jac (t n)) - truncated (jac (t n)) := by
  unfold SwitchBound at h
  push Not at h
  have pick (n : ℕ) : ∃ t : K, (t ≠ 0 ∧ t+1 ≠ 0) ∧
      δ * logHeight (jac t) + (n:ℝ) < logHeight (jac t) - truncated (jac t) := by
    obtain ⟨t,ht,hs,r,s,hbad⟩ := h (n:ℝ)
    exact ⟨t,⟨ht,hs⟩,hbad.trans_le (score_le ht hs r s)⟩
  choose t hreg hbad using pick
  refine ⟨t,hreg,?_,hbad⟩
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro n
  have hp := mul_nonneg hδ (logHeight_nonneg (jac (t n)))
  exact (le_add_of_nonneg_left hp).trans
    ((hbad n).le.trans (sub_le_self _ (truncated_nonneg _)))

theorem escape_finite {t : ℕ → K}
    (hh : Tendsto (fun n => logHeight (jac (t n))) atTop atTop)
    {S : Set K} (hS : S.Finite) : ∀ᶠ n in atTop, t n ∉ S := by
  obtain ⟨B,hB⟩ := (hS.image (fun x => logHeight (jac x))).bddAbove
  filter_upwards [hh.eventually (eventually_gt_atTop B)] with n hn hmem
  exact (not_le.mpr hn) (hB (Set.mem_image_of_mem _ hmem))

theorem escape_polynomial {t : ℕ → K}
    (hh : Tendsto (fun n => logHeight (jac (t n))) atTop atTop)
    {p : Polynomial K} (hp : p ≠ 0) : ∀ᶠ n in atTop, p.eval (t n) ≠ 0 := by
  filter_upwards [escape_finite hh p.roots.toFinset.finite_toSet] with n hn hzero
  exact hn (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hzero))

end FormalDerivative.Szpiro.FieldProfile.Line
