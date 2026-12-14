import FormalDerivativeCollatz.UniformIntervals

/-! Count windows inside [1,N] on which one invariant property holds
throughout. An odd source indexes two distinct odd starts of such windows. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

def OrbitInvariant (P : ℕ → Prop) : Prop := ∀ n, P (ordinary n) ↔ P n

theorem OrbitInvariant.iterates {P : ℕ → Prop} (hP : OrbitInvariant P) (n d : ℕ) :
    P (ordinary^[d] n) ↔ P n := by
  induction d with
  | zero => rfl
  | succ d ih => rw [iterate_succ_apply',hP,ih]

noncomputable def windows (P : ℕ → Prop) (m N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun n => n+m ≤ N ∧ ∀ i ≤ m, P (n+i))

noncomputable def oddWindows (P : ℕ → Prop) (m N : ℕ) : Finset ℕ :=
  (windows P m N).filter Odd

theorem mem_windows {P : ℕ → Prop} {m N n : ℕ} :
    n ∈ windows P m N ↔ 0 < n ∧ n+m ≤ N ∧ ∀ i ≤ m, P (n+i) := by
  classical
  simp only [windows,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩

theorem mem_single_window {P : ℕ → Prop} {N n : ℕ} :
    n ∈ windows P 0 N ↔ 0 < n ∧ n ≤ N ∧ P n := by
  simp [mem_windows]

theorem odd_window_transfer (m : ℕ) :
    ∃ K : ℕ, 1 < K ∧ ∀ (P : ℕ → Prop), OrbitInvariant P → ∀ N,
      2 * (oddWindows P 0 N).card ≤ (oddWindows P m (K*N)).card := by
  classical
  obtain ⟨C,d,_,hc,h⟩ := uniform_target_intervals (m+3)
  refine ⟨C*4,by omega,fun P hP N => ?_⟩
  let S := oddWindows P 0 N
  let W := oddWindows P m (C*4*N)
  have pair (x : ℕ) (hx : x ∈ S) :
      ∃ u : Finset ℕ, u.card = 2 ∧ ∀ z ∈ u, z ∈ W ∧ ordinary^[d] z = 3*x+1 := by
    obtain ⟨hmem,ho⟩ := mem_filter.mp hx
    obtain ⟨hp,hl,hx'⟩ := mem_single_window.mp hmem
    have hy : P (3*x+1) := by
      have := (hP x).mpr hx'
      simpa [ordinary,Nat.odd_iff.mp ho] using this
    obtain ⟨n,hn,hsize,hf⟩ := h (3*x+1) (by omega)
    have hmax : n+(m+3) ≤ C*4*N := by
      rw [mul_assoc]
      exact hsize.trans (Nat.mul_le_mul_left _ (by omega))
    have lift (j : ℕ) (hj : j ≤ 3) (hod : Odd (n+j)) :
        n+j ∈ W ∧ ordinary^[d] (n+j) = 3*x+1 := by
      refine ⟨mem_filter.mpr ⟨mem_windows.mpr ⟨by omega,by omega,?_⟩,hod⟩,
        (hf j (by omega)).1⟩
      intro i hi
      apply (hP.iterates _ d).mp
      rw [add_assoc,(hf (j+i) (by omega)).1]
      exact hy
    let j := (n+1)%2
    have hj : j ≤ 1 := by unfold j; omega
    refine ⟨{n+j,n+(j+2)},by simp,fun z hz => ?_⟩
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact lift j (by omega) (Nat.odd_iff.mpr (by unfold j; omega))
    · exact lift (j+2) (by omega) (Nat.odd_iff.mpr (by unfold j; omega))
  choose! f hf hg using pair
  have hdis : (S : Set ℕ).PairwiseDisjoint f := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro z hzx hzy
    have he := (hg x hx z hzx).2.symm.trans (hg y hy z hzy).2
    omega
  have hsub : S.biUnion f ⊆ W := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
    exact (hg x hx z hz).1
  have hc' := card_le_card hsub
  rw [card_biUnion hdis,sum_congr rfl hf,sum_const,smul_eq_mul,mul_comm] at hc'
  exact hc'

end FormalDerivativeCollatz
