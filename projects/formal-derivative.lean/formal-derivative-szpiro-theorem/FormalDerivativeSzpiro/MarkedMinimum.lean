import FormalDerivativeSzpiro.MarkedExactLayer

/-! The least adjusted height is attained, with the same slope and
constant as the original switch problem. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]

theorem second_minimum {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    IsLeast {x : ℝ | ∃ u : K, u ≠ 0 ∧ t ≠ u ∧ keepsLayers t u ∧
      logHeight (affine u) + archLoss t u = x} (2 * logHeight (affine t) - joint (-t)) := by
  constructor
  · obtain ⟨u, hu, hne, hex⟩ := exact_layer_point ht hs
    refine ⟨u, hu, hne, fun P => (hex P).le, ?_⟩
    have hf : (∑ᶠ P : Place K, lostLog t u (FinitePlace.mk P).val) = joint (-t) := by
      unfold joint
      apply finsum_congr
      intro P
      rw [lost_order P ht hs hu hne, hex P]
      split <;> simp
    have he := sum_lost ht hs hu hne
    rw [placeSum, hf] at he
    unfold archLoss
    linarith only [he]
  · rintro _ ⟨u, hu, hne, hk, rfl⟩
    linarith only [second_height ht hs hu hne hk]

theorem second_iff_switch_at (δ B : ℝ) :
    (∀ t : K, t ≠ 0 → t+1 ≠ 0 → ∃ u : K, u ≠ 0 ∧ t ≠ u ∧ keepsLayers t u ∧
      logHeight (affine u) + archLoss t u ≤ (1+δ) * logHeight (affine t) + B) ↔
    (∀ t : K, t ≠ 0 → t+1 ≠ 0 → ∀ r s,
      score t r s ≤ δ * logHeight (jac t) + B) := by
  constructor
  · intro h t ht hs r s
    obtain ⟨u, hu, hne, hk, hc⟩ := h t ht hs
    have hg := (score_joint ht hs).2 (show score t r s ∈
      {x : ℝ | ∃ r s, score t r s = x} from ⟨r,s,rfl⟩)
    rw [← logHeight_smul_eq_logHeight (jac t) (mul_ne_zero ht hs), ← scale_jac ht hs]
    linarith only [hg, hc, second_height ht hs hu hne hk]
  · intro h t ht hs
    obtain ⟨r, s, he⟩ := (score_joint ht hs).1
    obtain ⟨u, hu, hne, hk, hc⟩ := (second_minimum ht hs).1
    refine ⟨u, hu, hne, hk, ?_⟩
    have hb := h t ht hs r s
    rw [he, ← logHeight_smul_eq_logHeight (jac t) (mul_ne_zero ht hs), ← scale_jac ht hs] at hb
    linarith only [hb, hc]

end FormalDerivative.Szpiro.FieldProfile.Line
