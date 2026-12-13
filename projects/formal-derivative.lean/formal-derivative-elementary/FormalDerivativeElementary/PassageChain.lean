module

public import FormalDerivativeElementary.FirstPassage
import Mathlib.Tactic

public section

/-! A rising excursion forces disjoint windows in order. Every choice of sample points in them preserves the vertical separation. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem first_passage_chain {F : ℕ → ℝ} {l r w m : ℕ} {U : ℝ}
    (hlr : l ≤ r) (hu : 0 < U) (hbig : 2 * (m:ℝ) * U ≤ F r - F l)
    (hg : ∀ i j : ℕ, l ≤ i → i ≤ j → j ≤ r → j ≤ i+w+1 → F j - F i ≤ U) :
    ∃ x : Fin m → ℕ, (∀ i, l ≤ x i ∧ x i+w < r) ∧
      ∀ i j, i < j → x i+w < x j ∧
        ∀ u ∈ Icc (x i) (x i+w), ∀ v ∈ Icc (x j) (x j+w),
          ((j.val:ℝ)-i.val) * U < F v - F u := by
  let T (i : Fin m) := F l + 2 * ((i.val:ℝ)+1) * U
  have hlo (i : Fin m) : F l + U < T i := by
    unfold T
    linarith only [hu,mul_nonneg (Nat.cast_nonneg i.val) hu.le]
  have hhi (i : Fin m) : T i ≤ F r := by
    have hle : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
    unfold T
    linarith only [hbig,mul_le_mul_of_nonneg_right hle hu.le]
  choose x hx he hw hmin using fun i => first_passage_window hlr (hlo i) (hhi i) hg
  refine ⟨x,fun i => ⟨hx i,he i⟩,?_⟩
  intro i j hij
  have hle : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  have hgap := mul_le_mul_of_nonneg_right hle hu.le
  constructor
  · apply hmin i _ (hx j)
    have hj := (hw j (x j) (mem_Icc.mpr ⟨le_rfl,Nat.le_add_right _ _⟩)).1
    unfold T at hj ⊢
    linarith only [hj,hgap,hu]
  · intro u huv v hv
    have hi := (hw i u huv).2
    have hj := (hw j v hv).1
    unfold T at hi hj
    linarith only [hi,hj,hgap]

end FormalDerivativeElementary
