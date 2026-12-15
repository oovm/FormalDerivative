import FormalDerivativeCollatz.CoupledDensity
import FormalDerivativeCollatz.PreimageInterval

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

theorem sync_clock {k m n : ℕ} (hs : Synced k m n) :
    k + oddSteps k n ≤ 2*k ∧ ∀ i ≤ m,
    ordinary^[k + oddSteps k n] n = ordinary^[k + oddSteps k n] (n+i) ∧
    ordinaryOdds (k + oddSteps k n) n = ordinaryOdds (k + oddSteps k n) (n+i) := by
  constructor
  · have h : oddSteps k n ≤ k := by
      clear hs
      induction k with
      | zero => simp [oddSteps]
      | succ k ih => rw [oddSteps_succ]; omega
    omega
  intro i hi
  obtain ⟨hx,ho⟩ := hs i hi
  obtain ⟨hy,hc⟩ := shortcut_ordinary_counts (n+i) k
  rw [← ho] at hy hc
  exact ⟨(shortcut_ordinary_counts n k).1.trans (hx.trans hy.symm),
    (shortcut_ordinary_counts n k).2.trans hc.symm⟩

theorem no_early_hit {n k j : ℕ} (hn : 2^k < n) (hj : j ≤ k + oddSteps k n) :
    ordinary^[j] n ≠ 1 := by
  intro he
  have hex : ∃ b, ordinary^[b] n = 1 := ⟨j,he⟩
  have hf : ∀ b < Nat.find hex, ordinary^[b] n ≠ 1 := fun _ hb => Nat.find_min hex hb
  obtain ⟨t,ht,_,hx,_⟩ := ordinary_first_hit_counts (Nat.find_spec hex) hf
  have hm : Monotone (fun b => oddSteps b n) :=
    monotone_nat_of_le_succ (fun b => by rw [oddSteps_succ]; omega)
  have htk : t ≤ k := by
    by_contra! h
    have h₁ : oddSteps k n ≤ oddSteps t n := hm h.le
    have h₂ := Nat.find_min' hex he
    omega
  have hb (b : ℕ) : n ≤ 2^b * shortcut^[b] n := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ,mul_assoc,iterate_succ_apply']
      refine ih.trans (Nat.mul_le_mul_left _ ?_)
      unfold shortcut
      split <;> omega
  have hb' := hb t
  rw [hx,mul_one] at hb'
  exact hn.not_ge (hb'.trans (Nat.pow_le_pow_right (by decide) htk))

/-- Agreement at every visit to 1; both visit sets are allowed to be empty. -/
def SameHits (m n : ℕ) : Prop :=
  ∀ i ≤ m, ∀ j : ℕ, (ordinary^[j] n = 1 ↔ ordinary^[j] (n+i) = 1) ∧
    (ordinary^[j] n = 1 → ordinaryOdds j n = ordinaryOdds j (n+i))

theorem sync_same_hits {k m n : ℕ} (hn : 2^k < n) (hs : Synced k m n) :
    SameHits m n := by
  intro i hi j
  by_cases hj : j < k + oddSteps k n
  · have hx := no_early_hit hn hj.le
    have hy := no_early_hit (show 2^k < n+i by omega) (show j ≤ k + oddSteps k (n+i) by
      rw [← (hs i hi).2]; exact hj.le)
    exact ⟨iff_of_false hx hy,fun h => (hx h).elim⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
  obtain ⟨he,hc⟩ := (sync_clock hs).2 i hi
  generalize k + oddSteps k n = d at he hc ⊢
  constructor
  · rw [add_comm _ r,iterate_add_apply,iterate_add_apply,he]
  · intro _
    rw [ordinaryOdds_concat,ordinaryOdds_concat,hc,he]

/-- Transfer a uniform bound past a finite initial segment depending only on depth. -/
theorem uniform_of_sync (m : ℕ) (P : ℕ → Prop)
    (hp : ∀ k : ℕ, ∃ c : ℕ, ∀ n ≥ c, Synced k m n → P n) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a : ℕ, misses P a N < ε*N := by
  obtain ⟨k,L,hL⟩ := uniform_sync m (half_pos hε)
  obtain ⟨c,hc⟩ := hp k
  obtain ⟨M,hM⟩ := exists_nat_gt ((c:ℝ)/(ε/2))
  refine ⟨max L M,fun N hN a => ?_⟩
  have sub : ((range N).filter fun t => ¬ P (a+t)) ⊆
      ((range N).filter fun t => ¬ Synced k m (a+t)) ∪ range c := by
    intro t ht
    obtain ⟨ht,hf⟩ := mem_filter.mp ht
    by_cases h : t < c
    · exact mem_union_right _ (mem_range.mpr h)
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,fun hs => hf (hc _ (by omega) hs)⟩)
  have hbd : misses P a N ≤ misses (Synced k m) a N + c := by
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at h
    unfold misses
    exact_mod_cast h
  have hlt := (div_lt_iff₀ (half_pos hε)).mp
    (hM.trans_le (show (M:ℝ) ≤ N by exact_mod_cast (le_of_max_le_right hN)))
  linarith only [hbd,hlt,hL N (le_of_max_le_left hN) a]

theorem uniform_hits (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a : ℕ, misses (SameHits m) a N < ε*N :=
  uniform_of_sync m _ (fun k => ⟨2^k+1, fun _ hn => sync_same_hits hn⟩) hε

end FormalDerivativeCollatz.Coupling
