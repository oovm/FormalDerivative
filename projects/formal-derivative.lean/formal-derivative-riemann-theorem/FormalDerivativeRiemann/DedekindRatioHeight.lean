import FormalDerivativeRiemann.DedekindRatioExclusion

/-!
# 右半带零点迫使大约分高度的配对在同一尺度上越界
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem outsideRatioBox_height {H m n : ℕ} {t : ℝ}
    (h : (if matchedRatio (ratioBox H) m n then (0 : ℝ) else
      (heatTerm K m t * conj (heatTerm K n t)).re) ≠ 0) :
    0 < m ∧ 0 < n ∧ H < max (m / m.gcd n) (n / m.gcd n) := by
  have h0 : heatTerm K 0 t = 0 := by simp [heatTerm, heatCoeff]
  have hm : 0 < m := Nat.pos_of_ne_zero (fun he => h (by simp [he,h0]))
  have hn : 0 < n := Nat.pos_of_ne_zero (fun he => h (by simp [he,h0]))
  refine ⟨hm,hn,lt_of_not_ge fun hle => ?_⟩
  obtain ⟨hm',hn'⟩ := max_le_iff.mp hle
  exact h (ite_eq_left (small_reduced_ratio hm hn hm' hn'))

theorem outsideRatioBox_exceeds {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a η : ℝ} (hη : 0 < η) (ha : 1/2 + η < a) (hρ : a < ρ.re)
    (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ ∀ᶠ N : ℕ in atTop,
      C * (t ^ (-a)) ^ 2 < outsideRatios K (ratioBox ⌊t ^ (-η)⌋₊) t N := by
  obtain ⟨t,ht,htδ,h⟩ := outsideRatios_exceeds K hz hlt
    (by linarith : 1/2 < a - η) (by linarith : a - η ≤ a) hρ C hδ
  refine ⟨t,ht,htδ,?_⟩
  filter_upwards [h] with N hN
  apply hN
  rw [ratioBox_card, Nat.cast_pow, show a - η - a = -η by ring]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2

end FormalDerivativeRiemann.Dedekind
