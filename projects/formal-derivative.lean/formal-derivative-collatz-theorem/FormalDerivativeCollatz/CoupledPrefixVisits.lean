import FormalDerivativeCollatz.CoupledPrefixChain

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {v N : ℕ}

/-- No hypothesis on the location of v. The first visited prefix
    may have any length, so it is omitted from the charge. -/
theorem prefix_visits_budget (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (S : Finset ℕ) (hs : S.Nonempty)
    (hn : ∀ t ∈ S, t ≤ N) (hv : ∀ t ∈ S, ∃ k : ℕ, v / 2^k = x t) :
    (∑ t ∈ S.erase (S.min' hs), (Nat.log 2 (x t)+1)) ≤ 7*N := by
  let m := S.min' hs
  have hm : m ∈ S := min'_mem _ hs
  have hl (t : ℕ) (ht : t ∈ S.erase m) : m < t :=
    lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase ht)) (ne_of_mem_erase ht).symm
  have charge {s t : ℕ} (hu : s ∈ S) (ht : t ∈ S) (hst : s < t) :
      Nat.log 2 (x t)+1 ≤ 7*(t-s) := by
    obtain ⟨k,hk⟩ := hv _ hu
    obtain ⟨l,hl'⟩ := hv _ ht
    simpa only [Nat.zero_add] using shared_prefix_height (i := 0) (v := v)
      (k := k) (l := l) h ho hst (by simpa using hk) (by simpa using hl')
  refine prefix_chain_budget (fun t => Nat.log 2 (x t)+1) 7 (S.erase m) N
    (fun t ht => hn _ (mem_of_mem_erase ht)) (fun t ht => (Nat.zero_le m).trans_lt (hl t ht)) ?_
  rintro t ht s hst (rfl|hu)
  · exact (charge hm (mem_of_mem_erase ht) (hl t ht)).trans
      (Nat.mul_le_mul_left _ (by omega))
  exact charge (mem_of_mem_erase hu) (mem_of_mem_erase ht) hst

/-- At most square-root many distinct prefixes can occur, in either
    temporal order and independently of the bit length of the source. -/
theorem prefix_visits_triangle (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (S : Finset ℕ) (hi : Set.InjOn x ↑S)
    (hn : ∀ t ∈ S, t ≤ N) (hv : ∀ t ∈ S, ∃ k : ℕ, v / 2^k = x t) :
    (S.card-1)*S.card ≤ 14*N := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  let A := S.erase (S.min' hs)
  let f := fun t => Nat.log 2 (x t)
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  have hin : Set.InjOn f ↑A := by
    intro i hi' j hj he
    have hu : i ∈ S := mem_of_mem_erase hi'
    have hw : j ∈ S := mem_of_mem_erase hj
    obtain ⟨k,hk⟩ := hv _ hu
    obtain ⟨l,hl⟩ := hv _ hw
    exact hi hu hw (shared_prefix_distinct hk hl (hp _) (hp _) he)
  have hb := prefix_chain_triangle (A.image f)
  rw [card_image_of_injOn hin,sum_image hin] at hb
  have ha : A.card = S.card-1 := card_erase_of_mem (min'_mem _ hs)
  have he : A.card+1 = S.card := by have := card_pos.mpr hs; omega
  rw [he,ha] at hb
  exact hb.trans ((Nat.mul_le_mul_left 2 (prefix_visits_budget h ho S hs hn hv)).trans
    (by omega))

end FormalDerivativeCollatz.Coupling
