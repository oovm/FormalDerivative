import FormalDerivativeCollatz.CoupledBandRecords

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Witnesses to failure of the "small odd, large even" order and
    of the reversed order of their images. Indices retain multiplicity. -/
def bandPairs (z : ℕ → ℕ) (n : ℕ) (out : Bool) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range n)).filter fun ij =>
    z ij.1 % 2 = 0 ∧ z ij.2 % 2 = 1 ∧
      (if out then shortcut (z ij.2) ≤ shortcut (z ij.1) else z ij.1 < z ij.2)

/-- All pairs in two separated parts of the sorted input list count.
    No chronology is imposed on the two occurrences. -/
theorem band_input_rectangle (z : ℕ → ℕ) (n c : ℕ) :
    ((range n).filter fun i => z i % 2 = 0 ∧ z i < c).card *
    ((range n).filter fun j => z j % 2 = 1 ∧ c ≤ z j).card ≤
    (bandPairs z n false).card := by
  rw [← card_product]
  apply card_le_card
  intro ij hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  obtain ⟨hi,he,hl⟩ := mem_filter.mp hi
  obtain ⟨hj,ho,hu⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,he,ho,by simpa using hl.trans_le hu⟩

/-- At the output cut, the affine +1 is absorbed by parity, even at
    the boundary. We include coincident images. -/
theorem band_output_rectangle (z : ℕ → ℕ) (n b : ℕ) (hb : b % 2 = 1) :
    ((range n).filter fun i => z i % 2 = 0 ∧ 3*b ≤ z i).card *
    ((range n).filter fun j => z j % 2 = 1 ∧ z j ≤ b).card ≤
    (bandPairs z n true).card := by
  rw [← card_product]
  apply card_le_card
  intro ij hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  obtain ⟨hi,he,hl⟩ := mem_filter.mp hi
  obtain ⟨hj,ho,hu⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,he,ho,?_⟩
  have h₁ := twice_shortcut (z ij.1)
  have h₂ := twice_shortcut (z ij.2)
  rw [he] at h₁
  rw [ho] at h₂
  simp only [ite_true,pow_zero,one_mul,add_zero,pow_one] at *
  omega

/-- Any two colliding predecessors of opposite parity on a single
    forward path have a common first time of entry into its cycle. -/
theorem band_collision_entry {z : ℕ → ℕ} (hz : ∀ i, z (i+1) = shortcut (z i))
    {i j : ℕ} (hij : i < j) (hne : z i ≠ z j) (he : z (i+1) = z (j+1)) :
    (∀ k > i, z k = z (k+(j-i))) ∧ ∀ l > i, z i ≠ z l := by
  have hp (k : ℕ) (hk : i < k) : z k = z (k+(j-i)) := by
    induction k, hk using Nat.le_induction with
    | base => rwa [show i+1+(j-i) = j+1 by omega]
    | succ k hk ih =>
      rw [show k.succ+(j-i) = k+(j-i)+1 by omega,hz k,hz (k+(j-i)),ih]
  refine ⟨hp,?_⟩
  intro l hl h
  have ht (s : ℕ) : z (i+s) = z (l+s) := by
    induction s with
    | zero => exact h
    | succ s ih => rw [Nat.add_succ,Nat.add_succ,hz,hz (l+s),ih]
  have hj := ht (j-i)
  rw [Nat.add_sub_of_le hij.le] at hj
  exact hne (h.trans ((hp l hl).trans hj.symm))

end FormalDerivativeCollatz.Coupling
