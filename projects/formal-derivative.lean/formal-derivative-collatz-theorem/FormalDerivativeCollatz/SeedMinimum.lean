import FormalDerivativeCollatz.PairSeed

/-! A zero step can always be prepended after multiplying by nine.
The least passing seed is monotone even when the minimizing word changes. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 850000

theorem seed_zero_path (k : ℕ) : ∀ j ≤ k, seedPath (8^k) j = 8^(k-j)*9^j := by
  intro j hj
  induction j with
  | zero => simp [seedPath]
  | succ j ih =>
    rw [seedPath_step,ih (by omega),show k-j = k-(j+1)+1 by omega,pow_succ' 8,
      pow_succ' 9,show 9*(8*8^(k-(j+1))*9^j) = 8*(8^(k-(j+1))*(9*9^j)) by ring]
    omega

theorem seed_zero_exists (k : ℕ) : SeedPrefix (8^(k+1)) k := by
  have he (j : ℕ) (hj : j < k) :
      8*seedPath (8^(k+1)) (j+1) = 9*seedPath (8^(k+1)) j := by
    rw [seed_zero_path _ _ (by omega),seed_zero_path _ _ (by omega),
      show k+1-j = k+1-(j+1)+1 by omega,pow_succ' 8,pow_succ' 9]
    ring
  refine ⟨by positivity,dvd_pow_self _ (by omega),fun j hj => ⟨(he j hj).ge,fun hl => ?_⟩⟩
  unfold pairBit
  rw [he _ hj,he _ hl]
  omega

theorem seed_nonempty (k : ℕ) : ∃ m, SeedPrefix m k := ⟨_,seed_zero_exists k⟩

noncomputable def minSeed (k : ℕ) : ℕ := by
  classical
  exact Nat.find (seed_nonempty k)

theorem minSeed_spec (k : ℕ) : SeedPrefix (minSeed k) k := by
  classical
  exact Nat.find_spec (seed_nonempty k)

theorem minSeed_le {m k : ℕ} (h : SeedPrefix m k) : minSeed k ≤ m := by
  classical
  exact Nat.find_min' (seed_nonempty k) h

theorem minSeed_mono : Monotone minSeed :=
  fun _ j h => minSeed_le ((minSeed_spec j).shorten h)

theorem minSeed_plateau (k : ℕ) :
    minSeed (k+1) = minSeed k ↔ SeedPrefix (minSeed k) (k+1) := by
  constructor
  · intro he
    rw [← he]
    exact minSeed_spec _
  · exact fun h => le_antisymm (minSeed_le h) (minSeed_mono (Nat.le_succ k))

end FormalDerivativeCollatz
