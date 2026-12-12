import FormalDerivativeSzpiro.MarkedWittOrders

/-! A nonconstant first coordinate already pays for the exceptional
zero differential. A common Frobenius scale does not evade the cost. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Type*} [Fintype J]
variable {c : J → WittVector p (ZMod p)} {z : J → ZMod p}
variable {a : WittVector p (ZMod p)[X]}

theorem witt_base_cost (hz : Function.Injective z) (ha : 0 < (a.coeff 0).natDegree)
    (h : ∀ j, wittContact a (c j) (z j) 1) :
    Fintype.card J * (p-1) + 1 ≤ max (p * (a.coeff 0).natDegree) (a.coeff 1).natDegree := by
  by_cases hw : wittSlope a = 0
  · have hp := (Fact.out : Nat.Prime p).pos
    have hn : Fintype.card J ≤ p := by
      simpa only [ZMod.card] using Fintype.card_le_of_injective z hz
    have hd := witt_root_degree hw 0 (by decide)
    have hr : 0 < ((wittRoot a).coeff 0).natDegree := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0, zero_mul] at hd
      omega
    have hd' : p ≤ (a.coeff 0).natDegree := hd ▸ Nat.le_mul_of_pos_left p hr
    apply le_trans _ (le_max_left _ _)
    apply le_trans _ (Nat.mul_le_mul_left p hd')
    apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right (p-1) hn) 1)
    rw [Nat.mul_sub, mul_one]
    have hpp := Nat.le_mul_of_pos_left p hp
    omega
  · have hn : derivative (a.coeff 0) ≠ 0 ∨ derivative (a.coeff 1) ≠ 0 := by
      by_contra! he
      exact hw ((witt_slope_zero_iff a).mpr he)
    simpa only [mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      witt_variable_budget hz h hn

theorem witt_scale_cost [Nonempty J] (hz : Function.Injective z)
    (ha : 0 < (a.coeff 0).natDegree) (s : ℕ)
    (h : ∀ j, wittContact a (c j) (z j) (p^s)) :
    p^s * (Fintype.card J * (p-1) + 1) ≤
      max (p * (a.coeff 0).natDegree) (a.coeff 1).natDegree := by
  induction s generalizing a with
  | zero =>
    rw [pow_zero, one_mul]
    exact witt_base_cost hz ha (by simpa only [pow_zero] using h)
  | succ s ih =>
    by_cases hw : wittSlope a = 0
    · have h0 := witt_root_degree hw 0 (by decide)
      have h1 := witt_root_degree hw 1 (by decide)
      have hr : 0 < ((wittRoot a).coeff 0).natDegree := by
        rw [← h0] at ha
        exact Nat.pos_of_mul_pos_right ha
      have hh := ih hr (fun j => (witt_root_contact hw (c j) (z j) (p^s)).mp
        (by rw [← pow_succ']; exact h j))
      have hm := Nat.mul_le_mul_right p hh
      rw [max_mul_of_nonneg _ _ (Nat.zero_le _), Nat.mul_assoc p, h0, h1] at hm
      rw [pow_succ, Nat.mul_right_comm]
      exact hm
    · have hn : derivative (a.coeff 0) ≠ 0 ∨ derivative (a.coeff 1) ≠ 0 := by
        by_contra! he
        exact hw ((witt_slope_zero_iff a).mpr he)
      have hb := witt_variable_budget hz h hn
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hb
      apply le_trans _ hb
      have hp := (Fact.out : Nat.Prime p).pos
      have hq : 1 ≤ p^(s+1) := pow_pos hp _
      have hn' : 1 ≤ Fintype.card J := Fintype.card_pos
      have he : p * p^(s+1) - 1 = p^(s+1) * (p-1) + (p^(s+1)-1) := by
        rw [Nat.mul_sub, mul_one, Nat.mul_comm (p^(s+1)) p]
        have := Nat.le_mul_of_pos_left (p^(s+1)) hp
        omega
      rw [he, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (p^(s+1))]
      have := Nat.le_mul_of_pos_left (p^(s+1)-1) hn'
      omega

end FormalDerivative.Szpiro.FieldProfile.Line
