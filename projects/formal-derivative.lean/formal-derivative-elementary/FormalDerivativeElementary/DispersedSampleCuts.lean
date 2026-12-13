module

public import FormalDerivativeElementary.AvoidFiniteStrips
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

public section

/-! Separate translated samples from simultaneous boundary hits by avoiding their pairwise differences. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- Distinct cuts cannot both be near samples under the same translation.
Indices of the samples are allowed to coincide. -/
@[expose] def dispersedCuts {α ι : Type*} (P : Finset α) (y : α → ℝ)
    (I : Finset ι) (c : ι → ℝ) (ε : ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ∀ p ∈ P, ∀ r ∈ P, ∀ x : ℝ,
    |y p + x - c i| ≤ ε → |y r + x - c j| ≤ ε → i = j

theorem choose_dispersed_cuts {α ι : Type*} (P : Finset α) (y : α → ℝ)
    (I : Finset ι) (a : ι → ℝ) {ε w : ℝ} (hε : 0 < ε)
    (hw : (I.card:ℝ) * (P.card:ℝ)^2 * (6*ε) ≤ w) :
    ∃ c : ι → ℝ, (∀ i ∈ I, c i ∈ Set.Icc (a i) (a i+w)) ∧ dispersedCuts P y I c ε := by
  induction I using Finset.induction_on with
  | empty => exact ⟨a,by simp,by simp [dispersedCuts]⟩
  | @insert i I hi ih =>
    have hsmall : (I.card:ℝ) * (P.card:ℝ)^2 * (6*ε) ≤ w := by
      refine le_trans ?_ hw
      have hle : (I.card:ℝ) ≤ (↑(insert i I).card:ℝ) :=
        Nat.cast_le.mpr (card_le_card (subset_insert i I))
      gcongr
    obtain ⟨c,hc,hd⟩ := ih hsmall
    let T := I ×ˢ (P ×ˢ P)
    let F := fun z : ι × α × α => c z.1 + y z.2.1 - y z.2.2
    have hcount : ((T.image F).card:ℝ) * (3*(2*ε)) ≤ w := by
      have hle : ((T.image F).card:ℝ) ≤ (I.card:ℝ) * (P.card:ℝ)^2 := by
        simpa only [T,card_product,Nat.cast_mul,sq] using
          (Nat.cast_le (α := ℝ)).mpr (card_image_le (s := T) (f := F))
      rw [show (3:ℝ)*(2*ε) = 6*ε by ring]
      exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans hsmall
    obtain ⟨u,hu,havoid⟩ := avoid_finite_strips (a := a i) _ (by positivity) hcount
    let d := Function.update c i u
    have di : d i = u := Function.update_self ..
    have dj (j) (hj : j ∈ I) : d j = c j :=
      Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    have clear (j) (hj : j ∈ I) (p) (hp : p ∈ P) (r) (hr : r ∈ P) (x : ℝ)
        (h₁ : |y p+x-d i| ≤ ε) (h₂ : |y r+x-d j| ≤ ε) : False := by
      have h := havoid _ (mem_image_of_mem F (show (j,p,r) ∈ T from
        mem_product.mpr ⟨hj,mem_product.mpr ⟨hp,hr⟩⟩))
      change 2*ε < |u-(c j+y p-y r)| at h
      rw [di] at h₁
      rw [dj j hj] at h₂
      rw [abs_le] at h₁ h₂
      exact h.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
    refine ⟨d,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [di]; exact hu
      · rw [dj j hj]; exact hc j hj
    · intro j hj k hk p hp r hr x hx hy
      rcases mem_insert.mp hj with hj' | hj'
      · subst j
        rcases mem_insert.mp hk with hk' | hk'
        · exact hk'.symm
        · exact (clear k hk' p hp r hr x hx hy).elim
      · rcases mem_insert.mp hk with hk' | hk'
        · subst k
          exact (clear j hj' r hr p hp x hy hx).elim
        · rw [dj j hj'] at hx
          rw [dj k hk'] at hy
          exact hd j hj' k hk' p hp r hr x hx hy

end FormalDerivativeElementary
