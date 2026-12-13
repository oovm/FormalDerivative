module

public import FormalDerivativeElementary.SpacedIntervalSelection
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

public section

/-! Choose separated windows in alternate blocks and subdivide each with a strictly positive gap. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

theorem spaced_block_grid {a L η : ℝ} (hL : 0 < L) (hη : 0 < η)
    {N : ℕ} (P : ℝ → Prop)
    (h : ∀ i ∈ range N, ∃ x : ℝ, a+2*L*i ≤ x ∧ x+η ≤ a+2*L*i+L ∧ P x) :
    ∃ S : Finset ℝ, S.card = N ∧ spacedStarts S η ∧
      ∀ x ∈ S, a ≤ x ∧ x+η ≤ a+2*L*N ∧ P x := by
  choose! f hf using h
  have hs {i j : ℕ} (hi : i ∈ range N) (hj : j ∈ range N) (hij : i < j) :
      f i + η < f j := by
    have hn : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    linarith only [(hf i hi).2.1,(hf j hj).1,mul_le_mul_of_nonneg_left hn hL.le,hL]
  refine ⟨(range N).image f,?_,?_,?_⟩
  · rw [card_image_of_injOn,card_range]
    intro i hi j hj he
    rcases lt_trichotomy i j with hlt | heq | hlt
    · linarith only [hs hi hj hlt,he,hη]
    · exact heq
    · linarith only [hs hj hi hlt,he,hη]
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · exact hs hi hj hlt
    · exact (lt_irrefl _ hxy).elim
    · linarith only [hs hj hi hlt,hxy,hη]
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hn : (i:ℝ)+1 ≤ N := by exact_mod_cast mem_range.mp hi
  have hp : 0 ≤ 2*L*(i:ℝ) := by positivity
  exact ⟨by linarith only [hp,(hf i hi).1],
    by linarith only [(hf i hi).2.1,mul_le_mul_of_nonneg_left hn hL.le,hL],(hf i hi).2.2⟩

theorem spaced_subdivide {S : Finset ℝ} {η w : ℝ} (hs : spacedStarts S η)
    (hw : 0 < w) {J : ℕ} (hj : 2*w*J ≤ η) :
    ∃ U : Finset ℝ, U.card = S.card*J ∧ spacedStarts U w ∧
      ∀ y ∈ U, ∃ x ∈ S, x ≤ y ∧ y+w ≤ x+η := by
  let f := fun p : ℝ × ℕ => p.1 + 2*w*p.2
  let V := S ×ˢ range J
  have hb (p : ℝ × ℕ) (hp : p ∈ V) : p.1 ≤ f p ∧ f p+w ≤ p.1+η := by
    have hn : (p.2:ℝ)+1 ≤ J := by exact_mod_cast mem_range.mp (mem_product.mp hp).2
    unfold f
    exact ⟨le_add_of_nonneg_right (by positivity),
      by linarith only [hw,hj,mul_le_mul_of_nonneg_left hn hw.le]⟩
  have hsep (p q : ℝ × ℕ) (hp : p ∈ V) (hq : q ∈ V) :
      p = q ∨ f p+w < f q ∨ f q+w < f p := by
    have hx := (mem_product.mp hp).1
    have hy := (mem_product.mp hq).1
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact .inr (.inl (((hb p hp).2.trans_lt (hs _ hx _ hy h)).trans_le (hb q hq).1))
    · rcases lt_trichotomy p.2 q.2 with h' | h' | h'
      · have hn : (p.2:ℝ)+1 ≤ q.2 := by exact_mod_cast h'
        right; left; unfold f
        linarith only [h,hw,mul_le_mul_of_nonneg_left hn hw.le]
      · exact .inl (Prod.ext h h')
      · have hn : (q.2:ℝ)+1 ≤ p.2 := by exact_mod_cast h'
        right; right; unfold f
        linarith only [h,hw,mul_le_mul_of_nonneg_left hn hw.le]
    · exact .inr (.inr (((hb q hq).2.trans_lt (hs _ hy _ hx h)).trans_le (hb p hp).1))
  refine ⟨V.image f,?_,?_,?_⟩
  · rw [card_image_of_injOn,show V = S ×ˢ range J from rfl,card_product,card_range]
    intro p hp q hq he
    rcases hsep p q hp hq with h | h | h
    · exact h
    · linarith
    · linarith
  · intro x hx y hy hxy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    rcases hsep p q hp hq with rfl | h | h
    · exact (lt_irrefl _ hxy).elim
    · exact h
    · linarith
  intro y hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  exact ⟨p.1,(mem_product.mp hp).1,hb p hp⟩

end FormalDerivativeElementary
