import FormalDerivativeSzpiro.MarkedPrefixPrice

/-! All prefix spaces live in the same coefficient table. Some node
must add at most the average number of independent rows. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Module Submodule
open scoped Classical

variable {K V I A B : Type*} [Field K] [Finite V] [Fintype I] {n d m : ℕ}

theorem prefix_rank_bound (z : Fin n → V → K) (u : Fin n → A → B → I → K)
    (a₀ : A) (k : ℕ) :
    prefixRank d m z u a₀ k ≤ Fintype.card (MinorSlots V I (d+m)) := by
  unfold prefixRank
  rw [← Module.finrank_pi K]
  exact Submodule.finrank_le _

theorem prefix_small_jump {D : ℕ} (hn : 0 < n) (r : ℕ → ℕ)
    (hD : r n ≤ D) :
    ∃ t : Fin n, n * (r (t.val+1) - r t.val) ≤ D := by
  by_contra! h
  have step (k : ℕ) (hk : k < n) :
      n * r k + (D+1) ≤ n * r (k+1) := by
    have h' := h ⟨k,hk⟩
    change D < n * (r (k+1) - r k) at h'
    rw [Nat.mul_sub] at h'
    omega
  have many (k : ℕ) (hk : k ≤ n) : k * (D+1) ≤ n * r k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans (step k hk)
  have h' := (many n le_rfl).trans (Nat.mul_le_mul_left n hD)
  rw [Nat.mul_succ] at h'
  omega

end FormalDerivative.Szpiro.FieldProfile.Line
