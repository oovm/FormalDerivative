import FormalDerivativeCollatz.CoupledLossCell

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {N H : ℕ}

/-- Both coordinates of a deep loss can be specified by short block
    indices. The initial value of the orbit does not enter either range. -/
theorem deep_loss_count (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hH : 0 < H) (S : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ S, DeepLoss x N H p.1 p.2) :
    S.card ≤ (N/H+1)*(9*N/H+1) := by
  have ha : S.card ≤ ((range (N/H+1)) ×ˢ (range (9*N/H+1))).card := by
    apply card_le_card_of_injOn (fun p => (p.1/H,lossClock x N p.2/H))
    · intro p hp
      have hx := hs p hp
      have hb : lossClock x N p.2 ≤ 9*N := by
        have := hx.right
        unfold lossClock
        omega
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx.left.le)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hb))⟩
    intro p hp q hq he
    obtain ⟨hs',ht⟩ := Prod.mk.inj he
    obtain ⟨hi,hj⟩ := loss_cell_unique h ho hH (hs p hp) (hs q hq) hs' ht
    exact Prod.ext hi hj
  simpa only [card_product,card_range] using ha

/-- A short target is encoded by its bit length; a short truncation by
    the number of discarded bits. The two ranges are disjoint. -/
def lossShortCode (x : ℕ → ℕ) (H i j : ℕ) : ℕ :=
  if Nat.log 2 (x j) < 13*H then Nat.log 2 (x j)
  else 13*H + (Nat.log 2 (x i) - Nat.log 2 (x j))

theorem shallow_loss_count (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hi : Set.InjOn x ↑(range N)) (S : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ S, p.1 < N ∧ p.2 < N ∧ dyadLoss (x p.1) (x p.2) = 1 ∧
      ¬ DeepLoss x N H p.1 p.2) : S.card ≤ N*(14*H) := by
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  have hc : S.card ≤ ((range N) ×ˢ (range (14*H))).card := by
    apply card_le_card_of_injOn (fun p => (p.1,lossShortCode x H p.1 p.2))
    · intro p h₁
      obtain ⟨ha,hb,hl,hn⟩ := hs p h₁
      refine mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr ?_⟩
      change lossShortCode x H p.1 p.2 < 14*H
      have hh : 13*H ≤ Nat.log 2 (x p.2) →
          Nat.log 2 (x p.1) < Nat.log 2 (x p.2)+H :=
        fun hh => lt_of_not_ge (fun hg => hn ⟨ha,hb,hl,hh,hg⟩)
      have hw := (loss_target_height h ho ha hb hl).2.1
      unfold lossShortCode
      split <;> omega
    rintro ⟨i,j⟩ h₁ ⟨u,v⟩ h₂ he
    obtain ⟨he,hd⟩ := Prod.mk.inj he
    change i = u at he
    subst u
    obtain ⟨ha,hb,hl,_⟩ := hs (i,j) h₁
    obtain ⟨hc,hv,hm,_⟩ := hs (i,v) h₂
    obtain ⟨_,he,k,hk⟩ := loss_target_height h ho ha hb hl
    obtain ⟨_,hf,l,hl'⟩ := loss_target_height h ho hc hv hm
    have hg : Nat.log 2 (x j) = Nat.log 2 (x v) := by
      change lossShortCode x H i j = lossShortCode x H i v at hd
      change Nat.log 2 (x j) ≤ Nat.log 2 (x i) at he
      change Nat.log 2 (x v) ≤ Nat.log 2 (x i) at hf
      unfold lossShortCode at hd
      split_ifs at hd <;> omega
    have hr := shared_prefix_distinct hk hl' (hp _) (hp _) hg
    exact Prod.ext rfl (hi (mem_range.mpr hb) (mem_range.mpr hv) hr)
  simpa only [card_product,card_range] using hc

end FormalDerivativeCollatz.Coupling
