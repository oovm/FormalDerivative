import FormalDerivativeCollatz.CoupledTreePrefix

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- An odd fork with a source below X. No restriction is made on the
number of even or odd steps on the side leading to 3u+1. -/
def SmallFork (X u : ℕ) : Prop :=
  ∃ v s : ℕ, 0 < v ∧ v < X ∧ shortcut^[s] v = 3*u+1

def forkLimit (r : ℕ) : ℕ := 31^r + 2*27^r*(5*r+1) + 5*r + 1

theorem forkLimit_power (r : ℕ) : forkLimit r ≤ 75*31^r := by
  have hh (i : ℕ) : 27^i*(5*i+1) ≤ 34*31^i := by
    induction i with
    | zero => decide
    | succ i ih =>
      have := Nat.pow_le_pow_left (by decide : 27 ≤ 31) i
      rw [pow_succ 27, pow_succ 31,
        show 27^i*27*(5*(i+1)+1) = 27*(27^i*(5*i+1)) + 135*27^i by ring]
      omega
  have := hh r
  have hr : r < 31^r := Nat.lt_pow_self (by decide)
  unfold forkLimit
  rw [mul_assoc 2]
  omega

/-- Distinct odd positions within a simple fine prefix. The finite
index set need not be an interval. -/
theorem small_fork_count {x n r : ℕ} (hi : Set.InjOn (fun t => shortcut^[t] x) (Set.Iio n))
    {A : Finset ℕ} {f : ℕ → ℕ} (hf : Set.InjOn f A)
    (ha : ∀ i ∈ A, f i < n ∧ shortcut^[f i] x % 2 = 1 ∧ SmallFork (32^r) (shortcut^[f i] x)) :
    A.card ≤ forkLimit r := by
  classical
  have hh (t : ℕ) : ∃ v s : ℕ, t ∈ A.image f →
      t < n ∧ shortcut^[t] x % 2 = 1 ∧ shortcut^[s] v = 3*shortcut^[t] x+1 ∧ v < 32^r := by
    by_cases ht : t ∈ A.image f
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
      obtain ⟨hlt, ho, v, s, _, hv, he⟩ := ha i hi
      exact ⟨v, s, fun _ => ⟨hlt, ho, he, hv⟩⟩
    exact ⟨0, 0, fun h => (ht h).elim⟩
  choose v a h using hh
  rw [← card_image_of_injOn hf]
  exact finite_fork_count (v := v) (a := a) hi
    (fun t ht => ⟨(h t ht).1, (h t ht).2.1, (h t ht).2.2.1⟩) r
    (fun t ht => (h t ht).2.2.2)

/-- Each odd block of length L supplies one witness if and only if it
is not completely free of small sources. One more block than the finite
capacity forces a missing block. -/
theorem sparse_fork_block {x n r : ℕ}
    (hi : Set.InjOn (fun t => shortcut^[t] x) (Set.Iio n))
    {f : ℕ → ℕ} (hf : StrictMono f) (L : ℕ)
    (ha : ∀ i < (forkLimit r+1)*L, f i < n ∧ shortcut^[f i] x % 2 = 1) :
    ∃ j ≤ forkLimit r, ∀ d < L, ¬ SmallFork (32^r) (shortcut^[f (j*L+d)] x) := by
  by_contra! hn
  have hw (j : ℕ) : ∃ d, j ≤ forkLimit r →
      d < L ∧ SmallFork (32^r) (shortcut^[f (j*L+d)] x) := by
    by_cases hj : j ≤ forkLimit r
    · obtain ⟨d, hd⟩ := hn j hj
      exact ⟨d, fun _ => hd⟩
    exact ⟨0, fun h => (hj h).elim⟩
  choose d hd using hw
  let A := range (forkLimit r+1)
  have hlt {i j : ℕ} (h : i < j) (h' : i ∈ A) : i*L+d i < j*L := by
    have := Nat.mul_le_mul_right L h
    rw [Nat.succ_mul] at this
    have := (hd i (Nat.le_of_lt_succ (mem_range.mp h'))).1
    omega
  have hin : Set.InjOn (fun j => f (j*L+d j)) A := by
    intro i hi j hj he
    have hh : i*L+d i = j*L+d j := hf.injective he
    rcases lt_trichotomy i j with h|h|h
    · have := hlt h hi; omega
    · exact h
    have := hlt h hj; omega
  have H := small_fork_count (r := r) hi hin (by
    intro i hi
    obtain ⟨h₁, h₂⟩ := ha _ (hlt (mem_range.mp hi) hi)
    exact ⟨h₁, h₂, (hd i (Nat.le_of_lt_succ (mem_range.mp hi))).2⟩)
  simp [A] at H

end FormalDerivativeCollatz.Coupling
