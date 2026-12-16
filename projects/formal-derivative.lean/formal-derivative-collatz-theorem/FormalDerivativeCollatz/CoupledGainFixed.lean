import FormalDerivativeCollatz.CoupledGainExact

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {d : ℕ}

/-- For fixed length the exact gain attains its supremum on every tail,
    even when distinct windows can merge before their last entry. -/
theorem exact_gain_max (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hd : 0 < d) (b : ℕ) :
    ∃ i ≥ b, ∀ j ≥ b, lagLevel x j d ≤ lagLevel x i d := by
  classical
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  let g := fun i => lagLevel x i d
  have he {i j : ℕ} (hij : x i = x j) : g i = g j := by
    unfold g lagLevel
    congr 1
    exact sum_congr rfl (fun t _ => by rw [odd_repeat_shift h ho hij t])
  by_contra! hn
  have build (n : ℕ) : ∃ S : Finset ℕ, S.card = n ∧ Set.InjOn x ↑S ∧
      ∀ k ∈ S, b ≤ k ∧ g b < g k := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨S,hc,hi,hs⟩ := ih
      obtain ⟨u,hu,hm⟩ := (insert b S).exists_max_image g ⟨b,mem_insert_self _ _⟩
      have hbu : b ≤ u := (mem_insert.mp hu).elim (fun e => e.ge) (fun e => (hs u e).1)
      obtain ⟨v,hv,hg⟩ := hn u hbu
      have hne : x v ∉ S.image x := by
        intro hh
        obtain ⟨k,hk,heq⟩ := mem_image.mp hh
        exact (ne_of_lt ((hm k (mem_insert_of_mem hk)).trans_lt hg)) (he heq)
      have hvs : v ∉ S := fun hh => hne (mem_image_of_mem x hh)
      refine ⟨insert v S,by rw [card_insert_of_notMem hvs,hc],?_,?_⟩
      · intro i hii j hj heq
        rcases mem_insert.mp hii with hiv|his
        · rcases mem_insert.mp hj with hjv|hjs
          · exact hiv.trans hjv.symm
          · exact (hne (mem_image.mpr ⟨j,hjs,heq.symm.trans (congrArg x hiv)⟩)).elim
        rcases mem_insert.mp hj with hjv|hjs
        · exact (hne (mem_image.mpr ⟨i,his,heq.trans (congrArg x hjv)⟩)).elim
        exact hi his hjs heq
      intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact ⟨hv,(hm b (mem_insert_self _ _)).trans_lt hg⟩
      exact hs k hk
  obtain ⟨S,hc,hi,hs⟩ := build (d*((4*d*x b+1)*d)+1)
  have hv (k : ℕ) (hk : k ∈ S) : ∃ t < d, x (k+t) ≤ 4*d*x b := by
    obtain ⟨t,ht,hl⟩ := exact_gain_low h hp hd (hs k hk).2
    exact ⟨t,ht,hl.le⟩
  have := gain_low_card h ho S hi hv
  omega

/-- A single prescribed window length suffices. The witness is an
    integer comparison with no rounding and no earlier-length tests. -/
theorem integerCollatz_iff_exact_gain (hd : 0 < d) :
    IntegerCollatz ↔ ∀ x a : ℕ → ℕ, (∀ t, 2^a t*x (t+1) = 3*x t+1) →
      (∀ t, Odd (x t)) → 1 < x 0 → ∃ j > 0,
      2^(∑ t ∈ range d, a t)*x d*x j <
      2^(∑ t ∈ range d, a (j+t))*x (j+d)*x 0 := by
  rw [integerCollatz_iff_odd]
  constructor
  · intro hall x a h ho hx
    have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
    obtain ⟨r,hr⟩ := hall x a h ho
    have hr' : 0 < r := by
      by_contra! hn
      have : r = 0 := by omega
      subst r
      omega
    have hg : lagLevel x 0 d < lagLevel x r d :=
      lt_of_not_ge fun hn => (gain_unit_wins h ho hx hr hd).not_ge (Int.floor_mono hn)
    exact ⟨r,hr',by simpa only [zero_add] using (exact_gain_test h hp 0 r d).mp hg⟩
  intro hall x a h ho
  obtain ⟨i,_,hm⟩ := exact_gain_max h ho hd 0
  refine ⟨i,?_⟩
  by_contra hn
  have hp (t : ℕ) : 0 < x (i+t) := by have := Nat.odd_iff.mp (ho (i+t)); omega
  have hs (t : ℕ) : 2^a (i+t)*x (i+(t+1)) = 3*x (i+t)+1 := by rw [← add_assoc,h]
  have h1 := hp 0
  obtain ⟨j,_,hw⟩ := hall (fun t => x (i+t)) (fun t => a (i+t)) hs
    (fun t => ho _) (by simp only [add_zero] at h1 ⊢; omega)
  have ht := exact_gain_test (x := fun t => x (i+t)) (a := fun t => a (i+t)) hs hp 0 j d
  simp only [zero_add] at ht
  have hg := ht.mpr hw
  exact (hm (i+j) (Nat.zero_le _)).not_gt (by simpa only [lagLevel,zero_add,add_assoc] using hg)

end FormalDerivativeCollatz.Coupling
