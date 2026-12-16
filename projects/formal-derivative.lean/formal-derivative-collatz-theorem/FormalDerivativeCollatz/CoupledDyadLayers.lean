import FormalDerivativeCollatz.CoupledBandCap

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Directed dyadic thresholds. The terminating zero arguments are
    defined by the same sum; the motion laws require positive inputs. -/
def dyadLayers (x y : ℕ) : ℕ :=
  ((range x).filter fun i => 2^(i+1)*y < x).card

theorem dyad_layers_pad {x y n : ℕ} (hy : 0 < y) (hn : x ≤ n) :
    dyadLayers x y = ((range n).filter fun i => 2^(i+1)*y < x).card := by
  unfold dyadLayers
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  have hl : i+1 < 2^(i+1) := Nat.lt_two_pow_self
  have hm := Nat.le_mul_of_pos_right (2^(i+1)) hy
  omega

/-- Moving the smaller argument down one dyadic level. -/
theorem dyad_layers_right {x y : ℕ} (hy : 0 < y) :
    dyadLayers x y = dyadLayers x (2*y) + if 2*y < x then 1 else 0 := by
  rw [dyad_layers_pad hy (Nat.le_succ x),card_filter, sum_range_succ',dyadLayers,card_filter]
  simp only [Nat.zero_add, pow_one, pow_succ 2 (_+1), mul_assoc]

/-- Moving the larger argument down one dyadic level. -/
theorem dyad_layers_left {x y : ℕ} (hy : 0 < y) :
    dyadLayers (2*x) y = dyadLayers x y + if y < x then 1 else 0 := by
  rw [dyad_layers_pad hy (show 2*x ≤ 2*x+1 by omega),
    dyad_layers_pad hy (show x ≤ 2*x by omega),card_filter,card_filter,sum_range_succ']
  simp only [Nat.zero_add, pow_one, pow_succ' 2 (_+1), mul_assoc,
    Nat.mul_lt_mul_left (by decide : 0 < 2)]

/-- The exact loss at odd inputs uses only their original values, not
    the logs of the states or a continuous approximation. -/
def dyadLoss (v w : ℕ) : ℕ :=
  ((range v).filter fun i =>
    2^(i+1)*w < v ∧ 3*v+1 ≤ 2^(i+1)*(3*w+1)).card

theorem dyad_odd_split {v w : ℕ} (hv : v%2 = 1) (hw : w%2 = 1) :
    dyadLayers v w = dyadLayers (shortcut v) (shortcut w) + dyadLoss v w := by
  have h₁ := twice_shortcut v
  have h₂ := twice_shortcut w
  rw [hv,pow_one] at h₁
  rw [hw,pow_one] at h₂
  let n := v + shortcut v
  let a (i : ℕ) := 2^(i+1)*w < v
  let b (i : ℕ) := 2^(i+1)*shortcut w < shortcut v
  have he (i : ℕ) : b i ↔ 2^(i+1)*(3*w+1) < 3*v+1 := by
    unfold b
    rw [← h₂,← h₁,mul_left_comm]
    exact (Nat.mul_lt_mul_left (by decide : 0 < 2)).symm
  have hba (i : ℕ) (hi : b i) : a i := by
    have hh := (he i).mp hi
    rw [mul_add,mul_one, mul_left_comm (2^(i+1)) 3] at hh
    have hp : 0 < (2:ℕ)^(i+1) := by positivity
    unfold a
    omega
  have hb : ((range n).filter a).filter b = (range n).filter b := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hba i h.2⟩,h.2⟩⟩
  have hc : ((range n).filter a).filter (fun i => ¬ b i) =
      (range v).filter (fun i => 2^(i+1)*w < v ∧ 3*v+1 ≤ 2^(i+1)*(3*w+1)) := by
    ext i
    simp only [mem_filter,mem_range,he,not_lt,a]
    have := Nat.le_mul_of_pos_right (2^(i+1)) (show 0 < w by omega)
    have : i+1 < 2^(i+1) := Nat.lt_two_pow_self
    dsimp [n]
    omega
  have hs := card_filter_add_card_filter_not (s := (range n).filter a) b
  rw [hb,hc] at hs
  rw [dyad_layers_pad (show 0 < w by omega) (show v ≤ n by dsimp [n]; omega),
      dyad_layers_pad (show 0 < shortcut w by omega)
        (show shortcut v ≤ n by dsimp [n]; omega)]
  exact hs.symm

end FormalDerivativeCollatz.Coupling
