import FormalDerivativeCollatz.CoupledLossPacking

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {N H : ℕ}

/-- All ordered losses on one distinct odd segment, at an arbitrary
    integer scale. Both time directions and output equality are included. -/
theorem loss_total_scale (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hi : Set.InjOn x ↑(range N)) (hH : 0 < H) :
    (∑ i ∈ range N, ∑ j ∈ range N, dyadLoss (x i) (x j)) ≤
      N*(14*H) + (N/H+1)*(9*N/H+1) := by
  classical
  let S := ((range N) ×ˢ (range N)).filter (fun p => dyadLoss (x p.1) (x p.2) = 1)
  let P := fun p : ℕ × ℕ => DeepLoss x N H p.1 p.2
  have he : S.card = ∑ i ∈ range N, ∑ j ∈ range N, dyadLoss (x i) (x j) := by
    unfold S
    rw [card_filter,sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hj : 0 < x j := by have := Nat.odd_iff.mp (ho j); omega
    have hh := dyad_loss_one (v := x i) hj
    change (if dyadLoss (x i) (x j) = 1 then 1 else 0) = dyadLoss (x i) (x j)
    split <;> omega
  have hd := deep_loss_count h ho hH (N := N) (S.filter P)
    (fun _ hp => (mem_filter.mp hp).2)
  have hs : (S.filter (fun p => ¬ P p)).card ≤ N*(14*H) := by
    apply shallow_loss_count h ho hi
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    obtain ⟨ht,hl⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    exact ⟨mem_range.mp ha,mem_range.mp hb,hl,hn⟩
  rw [← he,← card_filter_add_card_filter_not (s := S) P,add_comm]
  exact Nat.add_le_add hs hd

/-- A scale-free four-thirds bound, expressed without real powers:
    for any positive H with N ≤ H³, the count is at most 34 H⁴. -/
theorem loss_total_cubic (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hi : Set.InjOn x ↑(range N))
    (hH : 0 < H) (hn : N ≤ H^3) :
    (∑ i ∈ range N, ∑ j ∈ range N, dyadLoss (x i) (x j)) ≤ 34*H^4 := by
  have h₁ : N/H ≤ H^2 := by
    apply (mul_le_mul_iff_left₀ hH).mp
    exact (Nat.div_mul_le_self N H).trans (hn.trans_eq (by ring))
  have h₂ : 9*N/H ≤ 9*H^2 := by
    apply (mul_le_mul_iff_left₀ hH).mp
    exact (Nat.div_mul_le_self (9*N) H).trans ((Nat.mul_le_mul_left 9 hn).trans_eq (by ring))
  have h₃ : 0 < H^2 := by positivity
  calc
    _ ≤ _ := loss_total_scale h ho hi hH
    _ ≤ H^3*(14*H) + (2*H^2)*(10*H^2) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hn) (Nat.mul_le_mul (by omega) (by omega))
    _ = _ := by ring

end FormalDerivativeCollatz.Coupling
