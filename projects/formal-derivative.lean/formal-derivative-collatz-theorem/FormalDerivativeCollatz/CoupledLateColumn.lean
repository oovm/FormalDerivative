import FormalDerivativeCollatz.CoupledLateMeeting

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Force a common low word in a common short interval.  No independence
    between the two affine rows is assumed. -/
theorem many_common_bits (S : Finset ℕ) (k W C t : ℕ) (hw : 0 < W)
    (hs : ∀ x ∈ S, x < W*C) (hb : 2^k*C*t < S.card) :
    ∃ A ⊆ S, t < A.card ∧ ∀ x ∈ A, ∀ y ∈ A, x ≤ y →
      y-x < W ∧ ∃ d : ℕ, y = x+2^k*d := by
  let f := fun x : ℕ => (x%2^k,x/W)
  let V := range (2^k) ×ˢ range C
  have hm : Set.MapsTo f ↑S ↑V := by
    intro x hx
    refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),mem_range.mpr ?_⟩
    rw [Nat.div_lt_iff_lt_mul hw,mul_comm]
    exact hs x hx
  have he : ∃ w ∈ V, t < (S.filter (fun x => f x = w)).card := by
    by_contra! h
    have hle := sum_le_card_nsmul V (fun w => (S.filter (fun x => f x = w)).card) t h
    rw [← card_eq_sum_card_fiberwise hm] at hle
    simp only [V,card_product,card_range,smul_eq_mul] at hle
    exact hb.not_ge hle
  obtain ⟨w,_,ht⟩ := he
  refine ⟨_,filter_subset _ _,ht,?_⟩
  intro x hx y hy hxy
  have e := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  obtain ⟨er,ew⟩ := Prod.mk.inj e
  constructor
  · have ha := Nat.div_add_mod x W
    rw [ew] at ha
    have hb := Nat.div_add_mod y W
    have := Nat.mod_lt y hw
    omega
  · have ha := Nat.div_add_mod x (2^k)
    rw [er] at ha
    have hb := Nat.div_add_mod y (2^k)
    exact ⟨y/(2^k)-x/(2^k),by rw [Nat.mul_sub]; omega⟩

theorem same_bits_two_rows {x y k d l : ℕ} (hx : 0 < x) (he : y = x+2^k*d) (hl : l ≤ k) :
    oddSteps l y = oddSteps l x ∧ oddSteps l (9*y-1) = oddSteps l (9*x-1) ∧
    shortcut^[l] y = shortcut^[l] x + 3^oddSteps l x*(2^(k-l)*d) ∧
    shortcut^[l] (9*y-1) = shortcut^[l] (9*x-1) + 3^oddSteps l (9*x-1)*(2^(k-l)*(9*d)) := by
  have h : 9*y-1 = 9*x-1+2^k*(9*d) := by
    rw [show 2^k*(9*d) = 9*(2^k*d) by ring]
    omega
  rw [h,he]
  exact ⟨(row_prefix_shift x d k l hl).1,(row_prefix_shift (9*x-1) (9*d) k l hl).1,
    (row_prefix_shift x d k l hl).2,(row_prefix_shift (9*x-1) (9*d) k l hl).2⟩

end FormalDerivativeCollatz.Coupling
