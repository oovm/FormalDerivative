import FormalDerivativeCollatz.CoupledBinaryRows

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Two disjoint blocks share a set of suffixes, all giving the same two slopes. -/
theorem common_rows_with_slopes (S : Finset ℕ) (k H t : ℕ)
    (hs : ∀ v ∈ S, v < 2^k*H) (hbig : 2^k + H^2*((k+1)^2*t) < S.card) :
    ∃ a b i j : ℕ, ∃ R : Finset ℕ, a < b ∧ b < H ∧ i ≤ k ∧ j ≤ k ∧ t < R.card ∧
      ∀ r ∈ R, r < 2^k ∧ 2^k*a+r ∈ S ∧ 2^k*b+r ∈ S ∧
        oddSteps k (2^k*a+r) = i ∧ oddSteps k (9*(2^k*a+r)-1) = j := by
  obtain ⟨a,b,hab,hb,hlarge⟩ :=
    two_common_rows S (2^k) H ((k+1)^2*t) (by positivity) hs hbig
  let U := lowBits S (2^k) a ∩ lowBits S (2^k) b
  let f := fun r => (oddSteps k (2^k*a+r),oddSteps k (9*(2^k*a+r)-1))
  let V := range (k+1) ×ˢ range (k+1)
  have hodd (n : ℕ) : oddSteps k n < k+1 := by
    suffices ∀ l, oddSteps l n ≤ l from Nat.lt_succ_of_le (this k)
    intro l
    induction l with
    | zero => simp [oddSteps]
    | succ l ih => rw [oddSteps_succ]; omega
  have hmap : Set.MapsTo f ↑U ↑V :=
    fun _ _ => mem_product.mpr ⟨mem_range.mpr (hodd _),mem_range.mpr (hodd _)⟩
  have hgood : ∃ w ∈ V, t < (U.filter (fun r => f r = w)).card := by
    by_contra! h
    have hle := sum_le_card_nsmul V (fun w => (U.filter (fun r => f r = w)).card) t h
    rw [← card_eq_sum_card_fiberwise hmap] at hle
    simp only [V,card_product,card_range,smul_eq_mul,← sq] at hle
    exact (not_lt.mpr hle) hlarge
  obtain ⟨⟨i,j⟩,hij,ht⟩ := hgood
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  refine ⟨a,b,i,j,_,hab,hb,Nat.le_of_lt_succ (mem_range.mp hi),
    Nat.le_of_lt_succ (mem_range.mp hj),ht,?_⟩
  intro r hr
  obtain ⟨hu,he⟩ := mem_filter.mp hr
  obtain ⟨ha,hb⟩ := mem_inter.mp hu
  exact ⟨mem_range.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2,(mem_filter.mp hb).2,
    Prod.mk.inj he⟩

theorem row_prefix_shift (v d k l : ℕ) (hl : l ≤ k) :
    oddSteps l (v+2^k*d) = oddSteps l v ∧
    shortcut^[l] (v+2^k*d) = shortcut^[l] v + 3^oddSteps l v * (2^(k-l)*d) := by
  have h := shortcut_lift l v (2^(k-l)*d)
  rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le hl] at h

theorem row_pair_shift {v d k i j : ℕ} (hv : 0 < v)
    (hi : oddSteps k v = i) (hj : oddSteps k (9*v-1) = j) :
    oddSteps k (v+2^k*d) = i ∧ oddSteps k (9*(v+2^k*d)-1) = j ∧
    shortcut^[k] (v+2^k*d) = shortcut^[k] v + 3^i*d ∧
    shortcut^[k] (9*(v+2^k*d)-1) = shortcut^[k] (9*v-1) + 3^(j+2)*d := by
  have he : 9*(v+2^k*d)-1 = 9*v-1 + 2^k*(9*d) := by
    rw [show 2^k*(9*d) = 9*(2^k*d) by ring]
    omega
  obtain ⟨ha,hb⟩ := shortcut_lift k v d
  obtain ⟨hc,hd⟩ := shortcut_lift k (9*v-1) (9*d)
  rw [he,ha,hb,hc,hd,hi,hj]
  exact ⟨rfl,rfl,rfl,by ring⟩

end FormalDerivativeCollatz.Coupling
