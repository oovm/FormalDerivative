import FormalDerivativeCollatz.CoupledBandRises

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Start counting again at any visit, retaining the original clock. -/
theorem band_rises_add (x a b : ℕ) :
    bandRises x (a+b) = bandRises x a + bandRises (shortcut^[a] x) b := by
  induction b with
  | zero => simp [bandRises]
  | succ b ih =>
    have h₁ : shortcut^[b] (shortcut^[a] x) = shortcut^[a+b] x := by
      rw [← iterate_add_apply, Nat.add_comm b a]
    have h₂ : shortcut^[b+1] (shortcut^[a] x) = shortcut^[a+b+1] x := by
      rw [← iterate_add_apply, show b+1+a = a+b+1 by omega]
    rw [Nat.add_succ,bandRises,ih,bandRises, h₁, h₂, add_assoc]

/-- A repeated joint record is already a certificate for reaching one,
    without a bound on the length of a primitive orbit. -/
theorem band_record_separates {x i j : ℕ} (hx : 0 < x) (hij : i < j)
    (hs : shortcut^[i] x = shortcut^[j] x) (hr : bandRises x i = bandRises x j) :
    ∃ l < j, shortcut^[l] x = 1 := by
  have he : shortcut^[j-i] (shortcut^[i] x) = shortcut^[i] x := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, ← hs]
  have hz := band_rises_add x i (j-i)
  rw [Nat.add_sub_of_le hij.le] at hz
  by_contra! hn
  have h := band_rise_on_return (shortcut_pos_iterate hx i) (show 0 < j-i by omega) he
    (fun l hl => by rw [← iterate_add_apply]; exact hn _ (by omega))
  omega

/-- Low states with bounded upward crossing count cannot occupy an
    arbitrarily long prefix disjoint from one. -/
theorem band_record_limit {x N R : ℕ} (hx : 0 < x)
    (ha : ∀ i < N, shortcut^[i] x ≠ 1) (hr : bandRises x N ≤ R) :
    N ≤ 3^(Nat.log 3 x+2*R+1)*(R+1) := by
  let L := 3^(Nat.log 3 x+2*R+1)
  let f (i : ℕ) := (shortcut^[i] x,bandRises x i)
  have hc : (range N).card ≤ ((range L) ×ˢ (range (R+1))).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have ht := (band_rises_mono x (mem_range.mp hi).le).trans hr
      have he := band_rise_identity hx i
      have hl : shortcut^[i] x < L := by
        apply lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _)
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact mem_product.mpr ⟨mem_range.mpr hl,mem_range.mpr (by dsimp [f];omega)⟩
    intro i hi j hj he
    have hs : shortcut^[i] x = shortcut^[j] x := congrArg Prod.fst he
    have hr' : bandRises x i = bandRises x j := congrArg Prod.snd he
    rcases lt_trichotomy i j with h|h|h
    · obtain ⟨l,hl,he'⟩ := band_record_separates hx h hs hr'
      exact False.elim (ha l (hl.trans (mem_range.mp hj)) he')
    · exact h
    · obtain ⟨l,hl,he'⟩ := band_record_separates hx h hs.symm hr'.symm
      exact False.elim (ha l (hl.trans (mem_range.mp hi)) he')
  simpa only [card_product,card_range,L] using hc

end FormalDerivativeCollatz.Coupling
