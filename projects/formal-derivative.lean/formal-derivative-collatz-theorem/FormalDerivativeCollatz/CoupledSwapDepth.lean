import FormalDerivativeCollatz.CoupledSwapDigits

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x y a b : ℕ → ℕ}

/-- The entrance and exit moduli at a switch are both sharp.
    The matched prefix and suffix can be empty. -/
theorem swap_exact_depths (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (g : ∀ t, 2^b t*y (t+1) = 3*y t+1)
    (hx : ∀ t, Odd (x t)) (hy : ∀ t, Odd (y t)) (i j m r : ℕ)
    (hp : branchBlock a i m = branchBlock b j m)
    (ha : a (i+m) = 2) (ha' : a (i+m+1) = 1)
    (hb : b (j+m) = 1) (hb' : b (j+m+1) = 2)
    (hs : branchBlock a (i+m+2) r = branchBlock b (j+m+2) r) :
    x i ≡ y j [MOD 2^((branchBlock a i m).sum+1)] ∧
    ¬ x i ≡ y j [MOD 2^((branchBlock a i m).sum+2)] ∧
    x (i+m+2+r) ≡ y (j+m+2+r) [MOD 3^r] ∧
    ¬ x (i+m+2+r) ≡ y (j+m+2+r) [MOD 3^(r+1)] := by
  have hu := h (i+m)
  have hv := h (i+m+1)
  have hw := g (j+m)
  have hz := g (j+m+1)
  rw [ha] at hu
  rw [ha'] at hv
  rw [hb] at hw
  rw [hb'] at hz
  obtain ⟨he,hf,hl,hn⟩ := swap_boundary_digits (hy (j+m+1)) hu hv hw hz
  refine ⟨(swap_block_digits h g i j m hp 1).1.mpr ?_,?_,?_,?_⟩
  · exact (Nat.odd_iff.mp (hx (i+m))).trans (Nat.odd_iff.mp (hy (j+m))).symm
  · intro hh
    have hd : x (i+m) % 4 = y (j+m) % 4 :=
      (swap_block_digits h g i j m hp 2).1.mp hh
    omega
  · apply (swap_block_digits h g (i+m+2) (j+m+2) r hs 0).2.mpr
    simp only [Nat.ModEq,pow_zero,Nat.mod_one]
  intro hh
  have hd : x (i+m+2) % 3 = y (j+m+2) % 3 :=
    (swap_block_digits h g (i+m+2) (j+m+2) r hs 1).2.mp hh
  change x (i+m+2) % 3 = 2 at hl
  change y (j+m+2) % 3 = 1 at hn
  omega

/-- Different exit digits cannot disappear under arbitrarily many
    shared later divisions. The bound concerns real fixed entrances. -/
theorem swap_suffix_budget (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (g : ∀ t, 2^b t*y (t+1) = 3*y t+1)
    (hx : ∀ t, Odd (x t)) (hy : ∀ t, Odd (y t)) {i j r : ℕ}
    (hn : ¬ x i ≡ y j [MOD 3])
    (hs : branchBlock a i r = branchBlock b j r) :
    2^((branchBlock a i r).sum+1) + min (x i) (y j) ≤ max (x i) (y j) ∧
    3^r + min (x (i+r)) (y (j+r)) ≤ max (x (i+r)) (y (j+r)) := by
  have hb := (swap_block_digits h g i j r hs 1).1.mpr
    ((Nat.odd_iff.mp (hx (i+r))).trans (Nat.odd_iff.mp (hy (j+r))).symm)
  have ht := (swap_block_digits h g i j r hs 0).2.mpr (by simp only [Nat.ModEq,pow_zero,Nat.mod_one])
  have he : x i ≠ y j := by
    intro hxy
    exact hn (by rw [hxy])
  have hf : x (i+r) ≠ y (j+r) := by
    intro hxy
    exact hn ((swap_block_digits h g i j r hs 1).2.mp (by rw [hxy]))
  have aux {v w M : ℕ} (hd : v ≡ w [MOD M]) (hne : v ≠ w) :
      M + min v w ≤ max v w := by
    rcases lt_or_gt_of_ne hne with hl|hl
    · rw [min_eq_left hl.le,max_eq_right hl.le,add_comm]
      exact hd.add_le_of_lt hl
    rw [min_eq_right hl.le,max_eq_left hl.le,add_comm]
    exact hd.symm.add_le_of_lt hl
  exact ⟨aux hb he,aux ht hf⟩

end FormalDerivativeCollatz.Coupling
