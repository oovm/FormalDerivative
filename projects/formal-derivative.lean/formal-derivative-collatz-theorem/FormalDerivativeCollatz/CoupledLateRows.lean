import FormalDerivativeCollatz.CoupledLateSelection

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem separate_scaled_paths {x y X U H J W Q l m : ℕ} {g : ℝ} (hg : ClockGap J g)
    (hX : 0 < X) (hH : 0 < H) (hx : X ≤ x) (hxy : x ≤ y) (hy : y ≤ U)
    (hlo : x < y → Q ≤ y-x) (hhi : y-x ≤ W) (hw : W ≤ X)
    (hbudget : (W:ℝ)/X + (J:ℝ)/(3*H) < g) (hcost : J*U < H*Q)
    (hl : l ≤ J) (hm : m ≤ J) (ha : AboveUntil x H l) (hb : AboveUntil y H m)
    (he : shortcut^[l] x = shortcut^[m] y) : x = y ∧ l = m := by
  have ht : ((y:ℝ)-x)/x ≤ (W:ℝ)/X := by
    rw [← Nat.cast_sub hxy]
    have hpos : 0 < x := hX.trans_le hx
    apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hhi) (by positivity))
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr hx)
  have hs (h : x < y) := (Nat.mul_le_mul_left J hy).trans_lt
    (hcost.trans_le (Nat.mul_le_mul_left H (hlo h)))
  exact separate_until_drop hg (hX.trans_le hx) hxy (by omega) hH hl hm
    ((add_le_add_left ht _).trans_lt hbudget) hs ha hb he

def lateRow (c : Bool) (v : ℕ) := if c then 9*v-1 else v

theorem same_column_bounds {v w Q d X W U : ℕ} (hv : X ≤ v) (hp : 0 < X)
    (he : w = v+Q*d) (hb : w-v ≤ W) (hu : 9*w-1 ≤ U) (c : Bool) :
    X ≤ lateRow c v ∧ lateRow c v ≤ lateRow c w ∧ lateRow c w ≤ U ∧
    (lateRow c v < lateRow c w → Q ≤ lateRow c w - lateRow c v) ∧
    lateRow c w - lateRow c v ≤ 9*W ∧ (lateRow c v = lateRow c w → v = w) := by
  have hd : v < w → Q ≤ w-v := by
    intro h
    have he' : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
    have := Nat.le_mul_of_pos_right Q he'
    omega
  cases c <;> simp only [lateRow,Bool.false_eq_true,↓reduceIte] <;> omega

theorem separate_column {v w Q d X W U H J l m : ℕ} {g : ℝ} (hg : ClockGap J g)
    (hv : X ≤ v) (hp : 0 < X) (he : w = v+Q*d) (hb : w-v ≤ W) (hu : 9*w-1 ≤ U)
    (hh : 0 < H) (hw : 9*W ≤ X) (hbudget : ((9*W:ℕ):ℝ)/X + (J:ℝ)/(3*H) < g)
    (hcost : J*U < H*Q) (hl : l ≤ J) (hm : m ≤ J) (c : Bool)
    (ha : AboveUntil (lateRow c v) H l) (hz : AboveUntil (lateRow c w) H m)
    (eq : shortcut^[l] (lateRow c v) = shortcut^[m] (lateRow c w)) : v = w ∧ l = m := by
  obtain ⟨hx,hxy,hy,hlo,hhi,hinj⟩ := same_column_bounds hv hp he hb hu c
  obtain ⟨he',ht⟩ := separate_scaled_paths hg hp hh hx hxy hy hlo hhi hw hbudget hcost hl hm ha hz eq
  exact ⟨hinj he',ht⟩

end FormalDerivativeCollatz.Coupling
