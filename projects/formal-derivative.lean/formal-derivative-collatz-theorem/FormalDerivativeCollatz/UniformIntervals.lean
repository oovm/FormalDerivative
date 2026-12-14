import FormalDerivativeCollatz.BoundedGaps
import FormalDerivativeCollatz.UniformBridge

/-! One common clock and one common derivative work for every target prime
to three. Distinct targets therefore receive disjoint intervals. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A bounded translation of the same dilation for all targets. -/
theorem uniform_interval_formula (m : ℕ) :
    ∃ k r b c J : ℕ, 0 < b ∧ ∀ H > J, 2^J+3*c ≤ 2^H →
      ∀ y : ℕ, y%3 ≠ 0 → ∃ t j : ℕ, j ≤ J ∧ 2^H*y = 2^j+3*(c+3^r*t) ∧
        ∀ i ≤ m, ordinary^[k+r+(H+1)] (b+2^k*t+i) = y ∧
          ordinaryOdds (k+r+(H+1)) (b+2^k*t+i) = r+1 := by
  obtain ⟨k,b,r,c,hb,_,h⟩ := consecutive_unit_meeting m
  obtain ⟨J,hJ⟩ := uniform_one_odd_bridge r c
  refine ⟨k,r,b,c,J,hb,fun H hH hs y hy => ?_⟩
  obtain ⟨t,j,hj,he,hy',ho⟩ := hJ H hH hs y hy
  refine ⟨t,j,hj,he,fun i hi => ?_⟩
  obtain ⟨_,hp,hf⟩ := h i hi t
  have hc := (shortcut_ordinary_counts (b+i+2^k*t) k).2
  rw [hp] at hc
  rw [add_right_comm b,ordinaryOdds_concat,add_comm (k+r) (H+1),
    iterate_add_apply,hf,hc,hy',ho]
  exact ⟨rfl,rfl⟩

/-- The whole receiving interval is below a fixed multiple of the target.
The time, multiplier and odd count depend only on the requested length. -/
theorem uniform_target_intervals (m : ℕ) :
    ∃ C d o : ℕ, 0 < C ∧ ∀ y : ℕ, y%3 ≠ 0 → ∃ n : ℕ, 0 < n ∧ n+m ≤ C*y ∧
      ∀ i ≤ m, ordinary^[d] (n+i) = y ∧ ordinaryOdds d (n+i) = o := by
  obtain ⟨k,r,b,c,J,hb,h⟩ := uniform_interval_formula m
  let H := J+1+2^J+3*c
  have hH : J < H := by
    exact (Nat.lt_succ_self J).trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hs : 2^J+3*c ≤ 2^H :=
    (show 2^J+3*c ≤ H by unfold H; omega).trans (Nat.lt_pow_self (by decide : 1 < 2)).le
  refine ⟨b+m+2^k*2^H,k+r+(H+1),r+1,by positivity,fun y hy => ?_⟩
  obtain ⟨t,j,_,he,ht⟩ := h H hH hs y hy
  refine ⟨b+2^k*t,by omega,?_,ht⟩
  have hl : t ≤ 3^r*t := Nat.le_mul_of_pos_left _ (by positivity)
  have hu : t ≤ 2^H*y := by
    rw [he]
    exact hl.trans ((Nat.le_add_left _ _).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (Nat.le_add_left _ _)))
  have ha := Nat.mul_le_mul_left (2^k) hu
  have hm : b+m ≤ (b+m)*y := Nat.le_mul_of_pos_right _ (by omega)
  rw [add_mul,mul_assoc]
  omega

theorem disjoint_target_intervals {d n n' y y' m : ℕ}
    (h : ∀ i ≤ m, ordinary^[d] (n+i) = y)
    (h' : ∀ i ≤ m, ordinary^[d] (n'+i) = y') (hne : y ≠ y') :
    n+m < n' ∨ n'+m < n := by
  by_contra! he
  have ha := h (max n n' - n) (by omega)
  have hb := h' (max n n' - n') (by omega)
  rw [Nat.add_sub_of_le (le_max_left _ _)] at ha
  rw [Nat.add_sub_of_le (le_max_right _ _)] at hb
  exact hne (ha.symm.trans hb)

end FormalDerivativeCollatz
