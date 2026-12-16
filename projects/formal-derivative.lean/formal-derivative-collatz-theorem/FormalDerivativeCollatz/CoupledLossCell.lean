import FormalDerivativeCollatz.CoupledLossClock

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i j u v H N : ℕ}

/-- The two exceptional ranges (short target or short truncation) are
    counted by different coordinates in each prefix row. -/
structure DeepLoss (x : ℕ → ℕ) (N H i j : ℕ) : Prop where
  left : i < N
  right : j < N
  loss : dyadLoss (x i) (x j) = 1
  high : 13*H ≤ Nat.log 2 (x j)
  gap : Nat.log 2 (x j) + H ≤ Nat.log 2 (x i)

theorem loss_cell_order (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hH : 0 < H) (ha : DeepLoss x N H i j)
    (hb : DeepLoss x N H u v) (hs : i/H = u/H)
    (ht : lossClock x N j/H = lossClock x N v/H) (hle : i ≤ u) :
    i = u ∧ j = v := by
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  have hx := (loss_target_height h ho ha.left ha.right ha.loss).1
  have hy := (loss_target_height h ho hb.left hb.right hb.loss).1
  have hw (t : ℕ) (hh : 13*H ≤ Nat.log 2 (x t)) : 2^(13*H) ≤ x t :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans (Nat.pow_log_le_self 2 (hp t).ne')
  have hc := loss_bucket_step hH ht
  have hd := loss_bucket_step hH ht.symm
  obtain ⟨he,hr⟩ := loss_cut_sync h ho hH (loss_bucket_step hH hs) (loss_bucket_step hH hs.symm)
    (loss_clock_order h ho hy hc) (loss_clock_order h ho hx hd)
    (hw i (ha.high.trans ((Nat.le_add_right _ _).trans ha.gap)))
    (hw u (hb.high.trans ((Nat.le_add_right _ _).trans hb.gap)))
    (hw j ha.high) (hw v hb.high) ha.loss hb.loss
  rcases hle.eq_or_lt with hl|hl
  · exact ⟨hl,by omega⟩
  have hl' : lagTail x (i+(u-i)) - lagTail x (j+(u-i)) <
      lagTail x (i+1) - lagTail x (j+1) := by
    rwa [show i+(u-i) = u by omega,show j+(u-i) = v by omega]
  have hm := loss_cut_return_bound h ho (show 0 < u-i by omega) hl'
  rw [show i+(u-i) = u by omega] at hm
  have hh := loss_height_mul (hp j) hm.le
  have hg := hb.gap
  unfold lossClock at hd
  omega

/-- One cell contains at most one deep loss. No injectivity of the
    orbit is used here; that assumption is only needed for short rows. -/
theorem loss_cell_unique (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hH : 0 < H) (ha : DeepLoss x N H i j)
    (hb : DeepLoss x N H u v) (hs : i/H = u/H)
    (ht : lossClock x N j/H = lossClock x N v/H) :
    i = u ∧ j = v := by
  rcases le_total i u with hi|hi
  · exact loss_cell_order h ho hH ha hb hs ht hi
  obtain ⟨he,hf⟩ := loss_cell_order h ho hH hb ha hs.symm ht.symm hi
  exact ⟨he.symm,hf.symm⟩

end FormalDerivativeCollatz.Coupling
