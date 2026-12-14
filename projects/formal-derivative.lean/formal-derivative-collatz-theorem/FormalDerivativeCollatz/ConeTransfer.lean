import FormalDerivativeCollatz.OrderedRelay

/-! A target block with small enough relative width fits every prescribed
cone. The level shift remains fixed as the block doubles. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {a b t : ℕ}

theorem relay_window_bracket (ha : 0 < a) (ht : 0 < t) (hw : a*(t+1) < b*t) :
    ∃ q l h : ℕ, 2^l*3^q*a < 2^h*(3*t) ∧ 2^h*(3*(t+1)) < 2^l*3^q*b := by
  obtain ⟨q,l,h,hl,hu⟩ := dyadic_ternary_bracket (by positivity) hw
    (show 0 < 3*t*(t+1) by positivity)
  refine ⟨q,l,h,?_,?_⟩
  · suffices he : 2^l*3^q*a*(t+1) < 2^h*(3*t)*(t+1) from Nat.lt_of_mul_lt_mul_right he
    simpa only [mul_assoc] using hl
  · suffices he : 2^h*(3*(t+1))*t < 2^l*3^q*b*t from Nat.lt_of_mul_lt_mul_right he
    convert hu using 1 <;> ring

theorem relay_window_cuts {q l h : ℕ} (hl : 2^l*3^q*a < 2^h*(3*t))
    (hu : 2^h*(3*(t+1)) < 2^l*3^q*b) (j : ℕ) :
    2^(j+(l+7*q))*a ≤ relayCut q h (3*(2^j*t)) ∧
    relayCut q h (3*(2^j*(t+1))) ≤ 2^(j+(l+7*q))*b := by
  constructor
  · rw [relayCut,Nat.le_div_iff_mul_le (by positivity)]
    have he := Nat.mul_le_mul_left (2^(7*q)*2^j) hl.le
    rw [pow_add,pow_add]
    convert he using 1 <;> ring
  · apply Nat.div_le_of_le_mul
    have he := Nat.mul_le_mul_left (2^(7*q)*2^j) hu.le
    rw [pow_add,pow_add]
    convert he using 1 <;> ring

theorem cone_pair_transfer (ha : 0 < a) (ht : 0 < t) (hw : a*(t+1) < b*t) :
    ∃ d : ℕ, ∀ j : ℕ, coneMass (jumpMass MissesOne) t (t+1) j ≤
      2^d * coneMass (bitVariation MissesOne) a b (j+d) := by
  obtain ⟨q,l,h,hl,hu⟩ := relay_window_bracket ha ht hw
  refine ⟨l+7*q,fun j => ?_⟩
  obtain ⟨h₁,h₂⟩ := relay_window_cuts hl hu j
  have he := (relay_block_bound q h (Nat.mul_le_mul_left (2^j) (Nat.le_succ t))).trans
    (sub_le_sub (variation_mono h₂) (variation_mono h₁))
  unfold coneMass
  rw [pow_add (2:ℝ) j,← div_div,mul_div_cancel₀ _ (by positivity)]
  exact div_le_div_of_nonneg_right he (by positivity)

theorem ThinCone.pair_cell (ha : 0 < a) (hab : a < b) (ht : a < t)
    (hv : ThinCone (bitVariation MissesOne) a b) :
    ThinCone (jumpMass MissesOne) t (t+1) := by
  have hw : a*(t+1) < b*t := by
    nlinarith [Nat.mul_le_mul_right t (Nat.succ_le_of_lt hab)]
  obtain ⟨d,hd⟩ := cone_pair_transfer ha (ha.trans ht) hw
  exact Summable.of_nonneg_of_le (coneMass_nonneg (jumpMass_mono _) (Nat.le_succ _))
    hd (((summable_nat_add_iff d).mpr hv).mul_left _)

theorem ThinCone.pair_interval (ha : 0 < a) (hab : a < b)
    (hv : ThinCone (bitVariation MissesOne) a b) {u v : ℕ} (hu : a < u) (huv : u ≤ v) :
    ThinCone (jumpMass MissesOne) u v := by
  induction v, huv using Nat.le_induction with
  | base =>
    have he : coneMass (jumpMass MissesOne) u u = fun _ => 0 := by funext j; simp [coneMass]
    rw [ThinCone,he]
    exact summable_zero
  | succ n hn ih =>
    have hh := ThinCone.pair_cell ha hab (hu.trans_le hn) hv
    apply (Summable.add ih hh).congr
    intro j
    simp only [coneMass,← add_div]
    ring

end FormalDerivativeCollatz
