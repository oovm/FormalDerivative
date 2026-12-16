import FormalDerivativeCollatz.CoupledGainCount

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i j d L : ℕ}

/-- Every strict chain above the first winner is bounded independently
    of all subsequent comparison lengths and time gaps. -/
theorem gain_chain_bound (h : ∀ r, 2^a r*x (r+1) = 3*x r+1)
    (ho : ∀ r, Odd (x r)) (hl : L ≤ d) (hw : gainDigit x i d < gainDigit x j d)
    (he : ∀ c, L ≤ c → c < d → gainDigit x i c ≤ gainDigit x j c)
    (S : Finset ℕ) (hs : ∀ k ∈ S, GainWin x L j k)
    (ht : ∀ k ∈ S, ∀ l ∈ S, k < l → GainWin x L k l) :
    S.card ≤ d*((d*(3^d+1)+1)*d) := by
  have hp (r : ℕ) : 0 < x r := by have := Nat.odd_iff.mp (ho r); omega
  apply gain_low_card h ho S
  · intro k hk l hl' hkl
    rcases lt_trichotomy k l with hu|hu|hu
    · exact (gain_win_ne h ho (ht k hk l hl' hu) hkl).elim
    · exact hu
    exact (gain_win_ne h ho (ht l hl' k hk hu) hkl.symm).elim
  intro k hk
  obtain ⟨c,hc,hg⟩ := gain_inherit hl hw he (hs k hk)
  obtain ⟨u,hu,hm⟩ := gain_low_visit h hp hg
  exact ⟨u,hu.trans_le hc,hm.trans (Nat.mul_le_mul hc (Nat.add_le_add_right
    (Nat.pow_le_pow_right (by decide : 0 < 3) hc) 1))⟩

/-- Starting at any odd input there is a later or equal position with
    no strict improvement. A merger cannot extend a strict chain. -/
theorem gain_terminal (h : ∀ r, 2^a r*x (r+1) = 3*x r+1)
    (ho : ∀ r, Odd (x r)) (L b : ℕ) :
    ∃ i ≥ b, ∀ j > i, ¬ GainWin x L i j := by
  classical
  by_contra! hn
  obtain ⟨j,hj,d,hl,hw,he⟩ := hn b le_rfl
  have build (n : ℕ) : ∃ S : Finset ℕ, S.card = n ∧
      (∀ k ∈ S, j < k ∧ GainWin x L j k) ∧
      (∀ k ∈ S, ∀ l ∈ S, k < l → GainWin x L k l) := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨S,hc,hs,ht⟩ := ih
      let T := insert j S
      have hne : T.Nonempty := ⟨j,mem_insert_self _ _⟩
      let u := T.max' hne
      have hm (k : ℕ) (hk : k ∈ T) : k ≤ u := le_max' _ _ hk
      have hju := hm j (mem_insert_self _ _)
      obtain ⟨v,hv,hg⟩ := hn u (by omega)
      have hb (k : ℕ) (hk : k ∈ S) : k < v :=
        (hm k (mem_insert_of_mem hk)).trans_lt hv
      have hnew : GainWin x L j v := by
        rcases mem_insert.mp (show u ∈ insert j S from max'_mem _ hne) with hu|hu
        · rwa [hu] at hg
        exact gain_win_trans (hs u hu).2 hg
      refine ⟨insert v S,?_,?_,?_⟩
      · rw [card_insert_of_notMem (fun hh => (lt_irrefl v) (hb v hh)),hc]
      · intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · exact ⟨by omega,hnew⟩
        exact hs k hk
      intro k hkInsert l hlInsert hkl
      rcases mem_insert.mp hkInsert with hkv|hk
      · rcases mem_insert.mp hlInsert with hlv|hl'
        · omega
        have := hb l hl'
        omega
      rcases mem_insert.mp hlInsert with hlv|hl'
      · subst l
        have hku := hm k (mem_insert_of_mem hk)
        rcases hku.eq_or_lt with hu|hu
        · rwa [hu]
        have hus : u ∈ S := by
          rcases mem_insert.mp (show u ∈ insert j S from max'_mem _ hne) with hj'|hu'
          · have := (hs k hk).1
            omega
          exact hu'
        exact gain_win_trans (ht k hk u hus hu) hg
      exact ht k hk l hl' hkl
  obtain ⟨S,hc,hs,ht⟩ := build (d*((d*(3^d+1)+1)*d)+1)
  have hh := gain_chain_bound h ho hl hw he S (fun k hk => (hs k hk).2) ht
  omega

end FormalDerivativeCollatz.Coupling
