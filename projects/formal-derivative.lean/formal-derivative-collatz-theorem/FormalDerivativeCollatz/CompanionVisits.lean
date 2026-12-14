import FormalDerivativeCollatz.CompanionSpacing

/-! The cost of visits to a bounded set of companion values is paid
by a single logarithmic increment, even for scattered visits. -/

namespace FormalDerivativeCollatz

open Finset Real
set_option autoImplicit false
set_option maxHeartbeats 950000

noncomputable def companionHeight (x : ℕ → ℕ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  Real.log (((x i : ℝ) + c i) / c i)

variable {a x : ℕ → ℕ} {c : ℕ → ℝ}

theorem MinusCompanion.height_step (hc : MinusCompanion a c)
    (h : ∀ i, 2^a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i)) (i : ℕ) :
    (c i)⁻¹ / 3 ≤ companionHeight x c (i+1) - companionHeight x c i ∧
    companionHeight x c (i+1) - companionHeight x c i ≤ (c i)⁻¹ / 2 := by
  have ha (t : ℕ) : 0 < a t := (shortcut_odd_run (ho t) (h t) (ho _)).1
  have hl := hc.one_le ha i
  have hp : 0 < c i := by linarith
  have hn : 0 < c (i+1) := by linarith [hc.one_le ha (i+1)]
  have hd : 0 < 3*c i-1 := by linarith
  have hs : (2:ℝ)^a i * ((x (i+1) : ℝ) + c (i+1)) = 3 * ((x i : ℝ) + c i) := by
    simpa using hc.scale h 1 i
  have he : companionHeight x c (i+1) - companionHeight x c i =
      log (3*c i/(3*c i-1)) := by
    unfold companionHeight
    rw [← log_div (by positivity) (by positivity)]
    have ht : 3*c i-1 = 2^a i * c (i+1) := by linarith [hc.step i]
    rw [ht]
    congr 1
    field_simp
    <;> nlinarith [congrArg (fun z : ℝ => z * c i) hs]
  rw [he]
  constructor
  · refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos (by positivity))
    rw [inv_div]
    field_simp
    <;> ring
  · refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    <;> nlinarith

theorem MinusCompanion.height_window (hc : MinusCompanion a c)
    (h : ∀ i, 2^a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i)) (m r : ℕ) :
    (∑ t ∈ range r, (c (m+t))⁻¹) / 3 ≤ companionHeight x c (m+r) - companionHeight x c m ∧
    companionHeight x c (m+r) - companionHeight x c m ≤ (∑ t ∈ range r, (c (m+t))⁻¹) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,← Nat.add_assoc]
    obtain ⟨hl,hu⟩ := hc.height_step h ho (m+r)
    constructor <;> linarith [ih.1,ih.2]

theorem MinusCompanion.scattered_visits (hc : MinusCompanion a c)
    (h : ∀ i, 2^a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {m r : ℕ} {s : Finset ℕ} (hs : s ⊆ range r) {C : ℝ} (hp : 0 < C)
    (hb : ∀ t ∈ s, c (m+t) ≤ C) :
    (s.card : ℝ) ≤ 3*C * (companionHeight x c (m+r) - companionHeight x c m) := by
  have ha (t : ℕ) : 0 < a t := (shortcut_odd_run (ho t) (h t) (ho _)).1
  have hv : (s.card : ℝ) / C ≤ ∑ t ∈ range r, (c (m+t))⁻¹ := by
    calc
      _ = ∑ _t ∈ s, C⁻¹ := by simp [div_eq_mul_inv]
      _ ≤ ∑ t ∈ s, (c (m+t))⁻¹ := by
        apply sum_le_sum
        intro t ht
        exact (inv_le_inv₀ hp (zero_lt_one.trans_le (hc.one_le ha _))).mpr (hb t ht)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun t _ _ => inv_nonneg.mpr (hc.nonneg _))
  have ht := (hc.height_window h ho m r).1
  rw [div_le_iff₀ hp] at hv
  nlinarith [mul_le_mul_of_nonneg_right ht hp.le]

end FormalDerivativeCollatz
