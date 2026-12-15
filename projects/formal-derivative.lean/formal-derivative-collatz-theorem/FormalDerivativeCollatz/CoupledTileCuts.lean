import FormalDerivativeCollatz.CoupledTileLabels
import FormalDerivativeCollatz.CoupledCutRank

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- The sum of the numbers of active translates at all binary cuts is the
    sum of their lifetimes. Intervals are closed on the left only. -/
theorem tile_strip_sum {N r : ℕ} (lo hi : Fin r → ℕ)
    (_hle : ∀ i, lo i ≤ hi i) (hb : ∀ i, hi i ≤ N) :
    (∑ t ∈ range N, (univ.filter (fun i => lo i ≤ t ∧ t < hi i)).card) =
      ∑ i, (hi i - lo i) := by
  classical
  calc
    _ = ∑ t ∈ range N, ∑ i, if lo i ≤ t ∧ t < hi i then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro t _
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      have e : (range N).filter (fun t => lo i ≤ t ∧ t < hi i) = Ico (lo i) (hi i) := by
        ext t
        simp only [mem_filter,mem_range,mem_Ico]
        have := hb i
        omega
      rw [← sum_filter,e]
      simp

/-- At a cut, remove the late part from each translated endpoint.
    The remaining prefix lies on both sides, including when different
    translates have lost different subsets of their original terms. -/
theorem tile_cut_prefix {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A B : Submodule K V) {r : ℕ}
    (target late : Fin r → V) (ht : ∀ i, target i ∈ B) (hl : ∀ i, late i ∈ B)
    (he : ∀ i, target i - late i ∈ A)
    (hi : LinearIndependent K (fun i => target i - late i)) :
    r ≤ Module.finrank K ↥(A ⊓ B) := by
  exact tile_prefix_rank (A ⊓ B) _ hi (fun i => ⟨he i, B.sub_mem (ht i) (hl i)⟩)

/-- Integrate the independent translated prefixes. Both greedy bases
    belong to one space, but the right-hand list may also use endpoints. -/
theorem tile_cut_gain {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {N d r : ℕ} (A B : ℕ → Submodule K V)
    (left right : Fin d → ℕ) (lo hi : Fin r → ℕ)
    (hl : ∀ i, left i ≤ N) (hr : ∀ i, right i ≤ N)
    (hle : ∀ i, lo i ≤ hi i) (hb : ∀ i, hi i ≤ N)
    (ha : ∀ t < N, (∑ i, if t < left i then 1 else 0) + Module.finrank K (A t) =
      Module.finrank K ↥(A t ⊔ B t))
    (hz : ∀ t < N, Module.finrank K (B t) = ∑ i, if t < right i then 1 else 0)
    (hw : ∀ t < N, (univ.filter (fun i => lo i ≤ t ∧ t < hi i)).card ≤
      Module.finrank K ↥(A t ⊓ B t)) :
    (∑ i, left i) + (∑ i, (hi i - lo i)) ≤ ∑ i, right i := by
  rw [← cutRank_time left hl, ← cutRank_time right hr,
    ← tile_strip_sum lo hi hle hb, ← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  have h := mem_range.mp ht
  exact (Nat.add_le_add_left (hw t h) _).trans
    (le_of_eq ((cutRank_step (A t) (B t) _ (ha t h)).trans (hz t h)))

/-- One more exact stretch can cover at most the initial bit budget plus
    the time already spent. A gap charges one unit even for a one-sided edit. -/
theorem tile_edit_stretch {x y h u v l : ℕ} (hx : x < 2^h) (hy : y < 2^h)
    (hn : shortcut^[u] x ≠ shortcut^[v] y)
    (hw : ∀ i < l, shortcut^[i] (shortcut^[u] x) % 2 =
      shortcut^[i] (shortcut^[v] y) % 2) :
    l < max u v + h := by
  by_contra! he
  have hmod := parity_word_mod hw
  apply hn
  exact hmod.eq_of_lt_of_lt
    ((tile_dip_tail hx (le_max_left u v)).trans_le (Nat.pow_le_pow_right (by decide) he))
    ((tile_dip_tail hy (le_max_right u v)).trans_le (Nat.pow_le_pow_right (by decide) he))

end FormalDerivativeCollatz.Coupling
