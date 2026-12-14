import FormalDerivativeCollatz.PairReadoutSeparation
import FormalDerivativeCollatz.MixedPairCriterion

/-! Observe either the second slot of a long block or the coverage
of both slots. Each observation separately distinguishes all tables. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 800000

def SeparatesTables (b : ℕ → ℕ) (n r : ℕ) : Prop :=
  ∀ c d : ℕ → ℕ, (∀ i < n, c i ≤ 8) → (∀ i < n, d i ≤ 8) →
    (∀ j < r, shiftedTotal b c n j = shiftedTotal b d n j) → ∀ i < n, c i = d i

theorem DualPair.separates {u : ℕ → ℕ} (hu : DualPair u) (h0 : 0 < u 0)
    {s : ℕ} (hs : 64*(u 0+u 1+1) ≤ 8^s) (n : ℕ) :
    SeparatesTables (pairBit u) n (19*(n+2)+s) ∧
    SeparatesTables (fun j => pairBit u j + pairBit u (j+1)) n (19*(n+2)+s) := by
  constructor
  · intro c d hc hd he
    exact hu.1.prefix_separation h0 hc hd (by omega : 64*(u 0+1) ≤ 8^s) he
  · have hbits : (fun j => pairBit u j + pairBit u (j+1)) = pairBit (pairAdjacent u) :=
      funext (fun j => (hu.1.adjacent_bit j).symm)
    rw [hbits]
    intro c d hc hd he
    exact hu.2.prefix_separation (show 0 < pairAdjacent u 0 from Nat.add_pos_left h0 _) hc hd hs he

theorem MixedEntry.two_readouts {y : ℕ} (hy : MixedEntry y) {s : ℕ}
    (hs : 64*(y+8) ≤ 8^s) :
    ∃ u : ℕ → ℕ, DualPair u ∧ pairBit u 0 = 0 ∧ y+7 = 3*u 0 ∧
      ∀ n, SeparatesTables (pairBit u) n (19*(n+2)+s) ∧
        SeparatesTables (fun j => pairBit u j + pairBit u (j+1)) n (19*(n+2)+s) := by
  obtain ⟨u,hu,hb,he⟩ := (mixed_entry_iff _).mp hy
  have ht : 8*u 1 = 9*u 0+pairBit u 0 := (hu.1.bit 0).1
  exact ⟨u,hu,hb,he,hu.separates (by omega) (by omega : 64*(u 0+u 1+1) ≤ 8^s)⟩

end FormalDerivativeCollatz
