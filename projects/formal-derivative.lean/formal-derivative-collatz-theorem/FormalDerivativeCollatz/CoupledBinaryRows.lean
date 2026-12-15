import FormalDerivativeCollatz.CoupledInverseSeed
import FormalDerivativeCollatz.CoupledMiddleFirst

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Count a column once, and pay for each additional occurrence by an intersection. -/
theorem row_overlap_bound (F : ℕ → Finset ℕ) (I : Finset ℕ) (t : ℕ)
    (ht : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (F a ∩ F b).card ≤ t) :
    ∑ a ∈ I, (F a).card ≤ (I.biUnion F).card + I.card^2*t := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hold := ih (fun i hi j hj hne => ht i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hne)
    have hs : F a ∩ I.biUnion F ⊆ I.biUnion (fun b => F a ∩ F b) := by
      intro r hr
      obtain ⟨hr,hb⟩ := mem_inter.mp hr
      obtain ⟨b,hb,hrb⟩ := mem_biUnion.mp hb
      exact mem_biUnion.mpr ⟨b,hb,mem_inter.mpr ⟨hr,hrb⟩⟩
    have hu : (F a ∩ I.biUnion F).card ≤ I.card*t := by
      refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
      calc
        _ ≤ ∑ _ ∈ I, t := by
          apply sum_le_sum
          intro b hb
          exact ht a (mem_insert_self ..) b (mem_insert_of_mem hb)
            (by rintro rfl; exact ha hb)
        _ = _ := by simp
    have h := card_union_add_card_inter (F a) (I.biUnion F)
    rw [sum_insert ha,card_insert_of_notMem ha,biUnion_insert]
    nlinarith [Nat.zero_le (I.card*t)]

def lowBits (S : Finset ℕ) (Q a : ℕ) : Finset ℕ :=
  (range Q).filter (fun r => Q*a+r ∈ S)

theorem two_common_rows (S : Finset ℕ) (Q H t : ℕ) (hq : 0 < Q)
    (hs : ∀ x ∈ S, x < Q*H) (hbig : Q + H^2*t < S.card) :
    ∃ a b, a < b ∧ b < H ∧ t < (lowBits S Q a ∩ lowBits S Q b).card := by
  let F := lowBits S Q
  have hcover : S ⊆ (range H).biUnion (fun a => (F a).image (fun r => Q*a+r)) := by
    intro x hx
    have he := Nat.div_add_mod x Q
    have hh : x/Q < H := (Nat.div_lt_iff_lt_mul hq).mpr (by rw [mul_comm]; exact hs x hx)
    exact mem_biUnion.mpr ⟨x/Q,mem_range.mpr hh,mem_image.mpr
      ⟨x%Q,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x hq),by rwa [he]⟩,he⟩⟩
  have hsum : S.card ≤ ∑ a ∈ range H, (F a).card :=
    (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))
  have hsub : (range H).biUnion F ⊆ range Q := by
    intro r hr
    obtain ⟨_,_,hr⟩ := mem_biUnion.mp hr
    exact (mem_filter.mp hr).1
  by_contra! hn
  have ht : ∀ a ∈ range H, ∀ b ∈ range H, a ≠ b → (F a ∩ F b).card ≤ t := by
    intro a ha b hb h
    rcases h.lt_or_gt with h|h
    · exact hn a b h (mem_range.mp hb)
    · rw [inter_comm]
      exact hn b a h (mem_range.mp ha)
  have hl := hsum.trans (row_overlap_bound F (range H) t ht)
  have hu := card_le_card hsub
  rw [card_range] at hu hl
  omega

end FormalDerivativeCollatz.Coupling
