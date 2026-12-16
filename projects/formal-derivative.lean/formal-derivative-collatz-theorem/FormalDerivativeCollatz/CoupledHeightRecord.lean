import FormalDerivativeCollatz.CoupledHeightFall

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- A unit bound on one-step losses also bounds the time needed to
    reach any lower level. -/
theorem height_fall_time {h : ℕ → ℝ} {t s : ℕ} (hts : t ≤ s)
    (hl : ∀ i < s, h i - h (i+1) ≤ 1) :
    h t - h s ≤ (s : ℝ) - t := by
  induction s, hts using Nat.le_induction with
  | base => simp
  | succ s _ ih =>
    have ha := ih (fun i hi => hl i (by omega))
    have hb := hl s (by omega)
    push_cast
    linarith

/-- Uniform control of all prefix balances precludes a large
    drawdown from any preceding record. -/
theorem height_record_drop {h : ℕ → ℝ} {t n : ℕ} {B : ℝ} (ht : t ≤ n)
    (hp : ∀ i ≤ n, 0 ≤ h i) (hr : ∀ i ≤ n, h i ≤ h t)
    (hl : ∀ i < n, h i - h (i+1) ≤ 1)
    (hb : ∀ i ≤ n, |heightBalance h i| ≤ B)
    (hd : 2 ≤ h t - h n) :
    (h t - h n - 2)^2 ≤ 8*B := by
  classical
  let P (s : ℕ) := t ≤ s ∧ 2*h s ≤ h t + h n
  have hex : ∃ s, P s := ⟨n, ht, by linarith⟩
  let s := Nat.find hex
  have hs : s ≤ n := Nat.find_min' hex (show P n from ⟨ht,by linarith⟩)
  obtain ⟨hts,he⟩ : P s := Nat.find_spec hex
  have hts' : t < s := by
    apply lt_of_le_of_ne hts
    intro eq
    rw [← eq] at he
    linarith
  have hx (i : ℕ) (hi : t ≤ i) (his : i < s) : h t + h n < 2*h i := by
    exact lt_of_not_ge fun hle => Nat.find_min hex his ⟨hi,hle⟩
  have hf : ∀ i ∈ Ico t s, h s ≤ h i := by
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
    linarith only [he,hx i hi₁ hi₂]
  have hu := height_balance_fall hts (fun i hi => hp i (hi.trans hs))
    (fun i hi => hr i (hi.trans hs)) hf
  have h0 := hp n le_rfl
  have hm : 0 < h t := by linarith
  have h1 := (abs_le.mp (hb t ht)).2
  have h2 := (abs_le.mp (hb s hs)).1
  have h3 := (abs_nonneg _).trans (hb t ht)
  have hw : ((s : ℝ)-t)*h s ≤ 2*B := by
    apply le_of_mul_le_mul_right _ hm
    linarith only [hu, mul_le_mul_of_nonneg_left h1 (hp s hs),
      mul_le_mul_of_nonneg_left h2 hm.le, mul_le_mul_of_nonneg_right (hr s hs) h3]
  have hprev := hx (s-1) (by omega) (by omega)
  have hstep := hl (s-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ s by omega)] at hstep
  have ha : h t - h n - 2 ≤ 2*h s := by linarith only [h0,hprev,hstep]
  have htime := height_fall_time hts (fun i hi => hl i (hi.trans_le hs))
  have hc : h t - h n - 2 ≤ 2*((s : ℝ)-t) := by linarith only [he,htime]
  have hq := mul_le_mul hc ha (by linarith only [hd]) (by linarith only [hd,hc])
  linarith only [hq,hw]

end FormalDerivativeCollatz.Coupling
