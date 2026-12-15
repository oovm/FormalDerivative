import FormalDerivativeCollatz.CoupledTileBudget

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- The tile code may have variable durations. Equal successive codes transport
    the whole concatenated word, with the two local clocks aligned. -/
theorem tile_chain_word {ι : Type*} {x : ℕ} (t : ℕ → ℕ) (code : ℕ → ι)
    (ht : StrictMono t)
    (hd : ∀ i j, code i = code j → t (i+1) - t i = t (j+1) - t j)
    (hw : ∀ i j, code i = code j → ∀ v < t (i+1) - t i,
      shortcut^[v + t i] x % 2 = shortcut^[v + t j] x % 2)
    (h : ℕ) {i j : ℕ} (hc : ∀ k < h, code (i+k) = code (j+k)) :
    ∀ v < t (i+h) - t i, shortcut^[v + t i] x % 2 = shortcut^[v + t j] x % 2 := by
  induction h generalizing i j with
  | zero => simp
  | succ h ih =>
    intro v hv
    have he := hc 0 (Nat.succ_pos _)
    by_cases hlt : v < t (i+1) - t i
    · exact hw i j he v hlt
    have hl : t (i+1) - t i = t (j+1) - t j := hd i j he
    have hi : t i < t (i+1) := ht (Nat.lt_succ_self i)
    have hj : t j < t (j+1) := ht (Nat.lt_succ_self j)
    let u := v - (t (i+1) - t i)
    have hs : ∀ k < h, code (i+1+k) = code (j+1+k) := by
      intro k hk
      rw [show i+1+k = i+(k+1) by omega,show j+1+k = j+(k+1) by omega]
      exact hc (k+1) (by omega)
    rw [show i+(h+1) = i+1+h by omega] at hv
    have hu : u < t (i+1+h) - t (i+1) := by unfold u; omega
    have hu' : v = u + (t (i+1) - t i) := (Nat.sub_add_cancel (le_of_not_gt hlt)).symm
    have lui : v + t i = u + t (i+1) := by
      exact (congrArg (· + t i) hu').trans (by rw [add_assoc, Nat.sub_add_cancel hi.le])
    rw [hl] at hu'
    have luj : v + t j = u + t (j+1) := by
      exact (congrArg (· + t j) hu').trans (by rw [add_assoc, Nat.sub_add_cancel hj.le])
    rw [lui,luj]
    exact ih hs u hu

/-- No recurrence assumption on the symbolic code: a finite alphabet already
    gives two equal code windows among its first card^h + 1 starts. -/
theorem tile_chain_pair {ι : Type*} [Fintype ι] (code : ℕ → ι) (h : ℕ) :
    ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card ι ^ h ∧
      ∀ k < h, code (i+k) = code (j+k) := by
  let N := Fintype.card ι ^ h
  let f : Fin (N+1) → Fin h → ι := fun i k => code (i.val+k.val)
  have hn : ¬ Injective f := by
    intro hi
    have he := Fintype.card_le_of_injective f hi
    simp only [Fintype.card_fin,Fintype.card_fun] at he
    exact (Nat.not_succ_le_self N) he
  unfold Injective at hn
  push Not at hn
  obtain ⟨i,j,he,hij⟩ := hn
  have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ⟨i,j,hlt,Nat.le_of_lt_succ j.isLt,fun k hk => congrFun he ⟨k,hk⟩⟩
  · exact ⟨j,i,hlt,Nat.le_of_lt_succ i.isLt,fun k hk => congrFun he.symm ⟨k,hk⟩⟩

/-- The observed prefix need only be injective on the tile starts. This also
    applies to a first-return cycle as long as the last start precedes return. -/
theorem tile_chain_witness {ι : Type*} [Fintype ι] {x l : ℕ}
    (t : ℕ → ℕ) (code : ℕ → ι) (h : ℕ) (ht : StrictMono t)
    (hd : ∀ i j, code i = code j → t (i+1) - t i = t (j+1) - t j)
    (hw : ∀ i j, code i = code j → ∀ v < t (i+1) - t i,
      shortcut^[v + t i] x % 2 = shortcut^[v + t j] x % 2)
    (hl : ∀ i ≤ Fintype.card ι ^ h, l ≤ t (i+h) - t i)
    (hn : ∀ i j, i < j → j ≤ Fintype.card ι ^ h →
      shortcut^[t i] x ≠ shortcut^[t j] x) :
    ∃ a b : ℕ, a < b ∧ b ≤ t (Fintype.card ι ^ h) ∧
      shortcut^[a] x ≠ shortcut^[b] x ∧
      (∀ v < l, shortcut^[v+a] x % 2 = shortcut^[v+b] x % 2) ∧
      (2:ℤ)^l ∣ (shortcut^[a] x : ℤ) - shortcut^[b] x := by
  obtain ⟨i,j,hij,hj,hc⟩ := tile_chain_pair code h
  have he := tile_chain_word t code ht hd hw h hc
  have hv : ∀ v < l, shortcut^[v+t i] x % 2 = shortcut^[v+t j] x % 2 :=
    fun v hvl => he v (lt_of_lt_of_le hvl (hl i (hij.le.trans hj)))
  refine ⟨t i,t j,ht hij,ht.monotone hj,hn i j hij hj,hv,?_⟩
  have hg : ∀ v < l, shortcut^[v] (shortcut^[t i] x) % 2 =
      shortcut^[v] (shortcut^[t j] x) % 2 := by
    intro v hvl
    simpa only [iterate_add_apply] using hv v hvl
  simpa using Nat.modEq_iff_dvd.mp (parity_word_mod hg).symm

end FormalDerivativeCollatz.Coupling
