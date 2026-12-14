import FormalDerivativeCollatz.ScalePermutation

/-! Exact cylinder frequency for the family of genuine arrival points.
No assumption of independence on a single orbit is involved. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem scale_peak_class {c : ℕ} (hc : Odd c) (n r : ℕ) :
    scalePeak n ≡ c [MOD 2^(r+1)] ↔ scaleNext n ≡ shortcut c [MOD 2^r] := by
  have ht (v : ℕ) (hv : Odd v) : 2*shortcut v = 3*v+1 := by
    rw [twice_shortcut,Nat.odd_iff.mp hv,pow_one]
  unfold scaleNext
  rw [← Nat.ModEq.mul_left_cancel_iff' (by decide : (2:ℕ) ≠ 0)
    (a := shortcut (scalePeak n)) (b := shortcut c),ht _ (scale_peak_spec n).2,
    ht c hc,← pow_succ']
  exact ⟨fun h => (h.mul_left 3).add_right 1,fun h =>
    modEq_of_mul_left_cancel (coprime_two_pow_three _).symm (Nat.ModEq.add_right_cancel' 1 h)⟩

theorem scale_word_unique {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) (b : ℕ) :
    ∃! i : ℕ, i ∈ Ico b (b+2^w.sum) ∧ Realizes w (scalePeak i) := by
  by_cases hn : w = []
  · subst w
    refine ⟨b,⟨mem_Ico.mpr ⟨le_rfl,by simp⟩,trivial⟩,?_⟩
    rintro j ⟨hj,_⟩
    simp only [mem_Ico,List.sum_nil,pow_zero] at hj
    omega
  obtain ⟨c,_,hc,hr⟩ := realizes_class hn hw
  have hs : shortcut c % 2^w.sum ∈ range (2^w.sum) :=
    mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [← scale_block_image b w.sum] at hs
  obtain ⟨i,hi,he⟩ := mem_image.mp hs
  refine ⟨i,⟨hi,(hr _).mpr ((scale_peak_class hc i w.sum).mpr he)⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  have hmod := (scale_peak_class hc j w.sum).mp ((hr _).mp hj')
  exact scale_block_inj b w.sum hj hi (hmod.trans (Nat.ModEq.symm he))

theorem scale_many_odd (s : Finset ℕ) (b r : ℕ) (hs : s ⊆ Ico b (b+32^r))
    (ho : ∀ i ∈ s, 3*r ≤ oddSteps (5*r) (scaleNext i)) : s.card ≤ 31^r := by
  let f := fun i => scaleNext i % 2^(5*r)
  have hh : s ⊆ Ico b (b+2^(5*r)) := by
    rw [pow_mul]; exact hs
  have hi : Set.InjOn f (↑s : Set ℕ) :=
    (scale_block_inj b (5*r)).mono (show (↑s : Set ℕ) ⊆ ↑(Ico b (b+2^(5*r))) from hh)
  rw [← card_image_of_injOn hi]
  apply many_odd_card _ r
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    apply mem_range.mpr
    change scaleNext i % 2^(5*r) < 32^r
    rw [pow_mul]
    exact Nat.mod_lt _ (by positivity)
  · intro y hy
    obtain ⟨i,hsi,rfl⟩ := mem_image.mp hy
    have he := (shortcut_lift (5*r) (f i) (scaleNext i / 2^(5*r))).1
    unfold f at he ⊢
    rw [Nat.mod_add_div] at he
    exact (ho i hsi).trans_eq he

end FormalDerivativeCollatz
