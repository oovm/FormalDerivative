import FormalDerivativeCollatz.CoupledPrefixVisits

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {N : ℕ}

/-- All truncations, including the zero-bit truncation. Multiplicity
    of the same pair of times is never counted. -/
noncomputable def prefixRow (x : ℕ → ℕ) (v N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun j => ∃ k : ℕ, v / 2^k = x j)

theorem prefix_row_mem {v j : ℕ} :
    j ∈ prefixRow x v N ↔ j < N ∧ ∃ k : ℕ, v / 2^k = x j := by
  classical
  simp [prefixRow]

/-- This includes an initial prefix of unrestricted size. -/
theorem prefix_row_bound (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hi : Set.InjOn x ↑(range N)) (v : ℕ) :
    (prefixRow x v N).card ≤ Nat.sqrt (14*N)+1 := by
  let S := prefixRow x v N
  have hs : S ⊆ range N := fun j hj => mem_range.mpr (prefix_row_mem.mp hj).1
  have ht := prefix_visits_triangle (v := v) (N := N) h ho S
    (hi.mono (show (S : Set ℕ) ⊆ ↑(range N) from fun _ hj => hs hj))
    (fun j hj => (mem_range.mp (hs hj)).le) (fun j hj => (prefix_row_mem.mp hj).2)
  have hw : S.card-1 ≤ Nat.sqrt (14*N) :=
    Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ (Nat.sub_le S.card 1)).trans ht)
  change S.card ≤ _
  omega

/-- When the source itself is in the segment, the diagonal consumes
    one place in the row and contributes no strict loss. -/
theorem prefix_loss_row (ho : ∀ j, Odd (x j)) {i : ℕ} (hi' : i < N) :
    (∑ j ∈ range N, dyadLoss (x i) (x j)) + 1 ≤ (prefixRow x (x i) N).card := by
  classical
  have hp (j : ℕ) : 0 < x j := by have := Nat.odd_iff.mp (ho j); omega
  let R := prefixRow x (x i) N
  have hm : i ∈ R := prefix_row_mem.mpr ⟨hi',0,by simp⟩
  have hle : (∑ j ∈ range N, dyadLoss (x i) (x j)) ≤ (R.erase i).card := by
    have hsub : R.erase i ⊆ range N := fun j hj =>
      mem_range.mpr (prefix_row_mem.mp (mem_of_mem_erase hj)).1
    have hid : (∑ j ∈ range N, if j ∈ R.erase i then (1:ℕ) else 0) = (R.erase i).card := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
      simp
    rw [← hid]
    apply sum_le_sum
    intro j hj
    have hb := dyad_loss_one (v := x i) (hp j)
    by_cases he : dyadLoss (x i) (x j) = 1
    · obtain ⟨k,hk,hl,hu⟩ := (lag_loss_nat (hp j)).mp he
      have hne : j ≠ i := by
        intro he'
        subst j
        exact hl.not_ge (Nat.le_mul_of_pos_left _ (by positivity))
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hr : j ∈ R.erase i := mem_erase.mpr
        ⟨hne,prefix_row_mem.mpr ⟨mem_range.mp hj,t+1,(dyad_loss_prefix (hp j) hl hu).1⟩⟩
      simp [hr,he]
    have hz : dyadLoss (x i) (x j) = 0 := by omega
    simp [hz]
  rw [card_erase_of_mem hm] at hle
  have := card_pos.mpr (show R.Nonempty from ⟨i,hm⟩)
  change _ ≤ R.card
  omega

theorem prefix_loss_total (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hi : Set.InjOn x ↑(range N)) :
    (∑ i ∈ range N, ∑ j ∈ range N, dyadLoss (x i) (x j)) ≤ N * Nat.sqrt (14*N) := by
  calc
    _ ≤ ∑ _i ∈ range N, Nat.sqrt (14*N) := by
      apply sum_le_sum
      intro i hi'
      exact Nat.le_of_succ_le_succ ((prefix_loss_row ho (mem_range.mp hi')).trans
        (prefix_row_bound h ho hi _))
    _ = _ := by simp

end FormalDerivativeCollatz.Coupling
