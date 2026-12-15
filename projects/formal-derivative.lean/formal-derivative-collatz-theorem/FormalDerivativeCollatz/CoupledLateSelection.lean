import FormalDerivativeCollatz.CoupledLateScale

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- Discard parameters as soon as either of the two inputs drops too low. -/
theorem paired_early_bound (S : Finset ℕ) (b p : ℕ)
    (hs : ∀ v ∈ S, 2^(30*p) ≤ v ∧ 9*v-1 < b*2^(30*p)) :
    ∃ U ⊆ S, S.card ≤ U.card + 2*((21*p+1)*(b*2^(19*p))) ∧
      ∀ v ∈ U, ∀ j ≤ 21*p,
        2^(12*p) < shortcut^[j] v ∧ 2^(12*p) < shortcut^[j] (9*v-1) := by
  let B := earlySet b p
  let f := fun v : ℕ => 9*v-1
  let V := S.filter (fun v => f v ∈ B)
  have hv : V.card ≤ (21*p+1)*(b*2^(19*p)) := by
    refine (card_le_card_of_injOn f ?_ ?_).trans (earlySet_card b p)
    · exact fun _ hv => (mem_filter.mp hv).2
    · intro x _ y _ he
      unfold f at he
      omega
  let U := S \ (B ∪ V)
  have hu : S.card ≤ U.card + 2*((21*p+1)*(b*2^(19*p))) := by
    have ha := card_sdiff_add_card_inter S (B ∪ V)
    have hb := (card_le_card (inter_subset_right (s₁ := S) (s₂ := B ∪ V))).trans
      (card_union_le B V)
    have hc : B.card ≤ _ := earlySet_card b p
    unfold U
    omega
  refine ⟨U,sdiff_subset,hu,?_⟩
  intro v hv j hj
  obtain ⟨hvs,hn⟩ := mem_sdiff.mp hv
  obtain ⟨hlo,hhi⟩ := hs v hvs
  have hp : 0 < (2:ℕ)^(30*p) := by positivity
  have ht (x : ℕ) (ha : 2^(30*p) ≤ x) (hb : x < b*2^(30*p))
      (he : shortcut^[j] x ≤ 2^(12*p)) : x ∈ B := by
    simp only [B,earlySet,mem_filter]
    exact ⟨mem_Ico.mpr ⟨ha,hb⟩,j,mem_range.mpr (by omega),he⟩
  constructor
  · exact lt_of_not_ge fun h => hn (mem_union.mpr (Or.inl (ht v hlo (by omega) h)))
  · exact lt_of_not_ge fun h => hn (mem_union.mpr
      (Or.inr (mem_filter.mpr ⟨hvs,ht (9*v-1) (by omega) hhi h⟩)))

theorem paired_common_bits (S : Finset ℕ) (b p W C t : ℕ) (hw : 0 < W)
    (hs : ∀ v ∈ S, 2^(30*p) ≤ v ∧ 9*v-1 < b*2^(30*p)) (hm : ∀ v ∈ S, v < W*C)
    (hb : 2^(20*p)*C*t + 2*((21*p+1)*(b*2^(19*p))) < S.card) :
    ∃ A ⊆ S, t < A.card ∧
      (∀ v ∈ A, ∀ j ≤ 21*p,
        2^(12*p) < shortcut^[j] v ∧ 2^(12*p) < shortcut^[j] (9*v-1)) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≤ y → y-x < W ∧ ∃ d : ℕ, y = x+2^(20*p)*d := by
  obtain ⟨U,hu,hc,ht⟩ := paired_early_bound S b p hs
  obtain ⟨A,ha,hl,he⟩ := many_common_bits U (20*p) W C t hw
    (fun x hx => hm x (hu hx)) (by omega)
  exact ⟨A,ha.trans hu,hl,fun v hv => ht v (ha hv),he⟩

end FormalDerivativeCollatz.Coupling
