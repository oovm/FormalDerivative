import FormalDerivativeCollatz.CoupledLagCredit

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {b i j m n d N : ℕ} {k l : ℤ}

theorem lag_credit_cell (hp : ∀ t, 0 < x t)
    (hs : Summable (fun t => lagError (x t))) (hb : lagTail x b < 1) (hi : b ≤ i)
    (hc : lagCredit x i d m k) :
    d*binaryAngle < k ∧ (k:ℝ) < d*binaryAngle + 1 := by
  have ha := (lag_tail_decreases hp).antitone
  have ht := ha (show b ≤ i+m by omega)
  have hu := lag_tail_nonneg hp hs (i+d+1)
  have he := ha (Nat.le_add_right i d)
  constructor
  · linarith only [he,hc.2.2.1,lag_tail_level x i d]
  linarith only [ht,hu,hb,hc.2.2.2]

theorem lag_credit_separate (hp : ∀ t, 0 < x t)
    (hs : Summable (fun t => lagError (x t))) (hb : lagTail x b < 1)
    (hi : b ≤ i) (hij : i < j)
    (hu : ∃ k : ℤ, lagCredit x i d m k)
    (hv : ∃ l : ℤ, lagCredit x j d n l) : i+m < j := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨l,hl⟩ := hv
  have ha := lag_credit_cell hp hs hb hi hk
  have hc := lag_credit_cell hp hs hb (hi.trans hij.le) hl
  have he : k = l := by
    have h₁ : k < l+1 := by exact_mod_cast (show (k:ℝ) < l+1 by linarith)
    have h₂ : l < k+1 := by exact_mod_cast (show (l:ℝ) < k+1 by linarith)
    omega
  subst l
  exact lag_credit_disjoint hp hk hl hij

/-- At a fixed lag, charge both the chosen start and every position
    excluded by its actual stopping depth. The bound has no lag factor. -/
theorem lag_credit_pack (hp : ∀ t, 0 < x t)
    (hs : Summable (fun t => lagError (x t))) (hb : lagTail x b < 1)
    (S : Finset ℕ) (w : ℕ → ℕ) (hf : ∀ i ∈ S, b ≤ i ∧ i + d < N)
    (hc : ∀ i ∈ S, ∃ k : ℤ, lagCredit x i d (w i) k) :
    (∑ i ∈ S, (w i + 1)) ≤ N-b := by
  let f : ℕ → Finset ℕ := fun i => Icc i (i+w i)
  have hd : Set.PairwiseDisjoint (↑S : Set ℕ) f := by
    intro i hi j hj hne
    change i ∈ S at hi
    change j ∈ S at hj
    apply Finset.disjoint_left.mpr
    intro t ht hu
    obtain ⟨hta,htb⟩ := mem_Icc.mp ht
    obtain ⟨hua,hub⟩ := mem_Icc.mp hu
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have := lag_credit_separate hp hs hb (hf i hi).1 hlt (hc i hi) (hc j hj)
      omega
    have := lag_credit_separate hp hs hb (hf j hj).1 hlt (hc j hj) (hc i hi)
    omega
  have hsub : S.biUnion f ⊆ Ico b N := by
    intro t ht
    obtain ⟨i,hi,ht'⟩ := mem_biUnion.mp ht
    obtain ⟨hl,hu⟩ := mem_Icc.mp ht'
    obtain ⟨_,hw⟩ := hc i hi
    have ha := hw.2.1
    have he := hf i hi
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hd, Nat.card_Ico] at hcard
  have hsize (i : ℕ) : (f i).card = w i + 1 := by
    rw [show f i = Icc i (i+w i) from rfl,Nat.card_Icc]
    omega
  simp_rw [hsize] at hcard
  exact hcard

end FormalDerivativeCollatz.Coupling
