import FormalDerivativeCollatz.ReturnHeight

/-! A positive exponent word has a unary length budget, independent of
its realization by an integer. Appending one unit of budget either starts
a new exponent or increases the first exponent of a nonempty word. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

private def raiseHead : List ℕ → List ℕ
  | [] => []
  | a :: w => (a+1) :: w

def arrivalWords : ℕ → ℕ → Finset (List ℕ)
  | _, 0 => {[]}
  | 0, _+1 => ∅
  | b+1, k+1 => (arrivalWords b k).image (List.cons 1) ∪
      (arrivalWords b (k+1)).image raiseHead

theorem mem_arrivalWords {b k : ℕ} {w : List ℕ} (hw : ∀ a ∈ w, 0 < a)
    (hk : w.length = k) (hb : w.sum ≤ b) : w ∈ arrivalWords b k := by
  induction b generalizing k w with
  | zero =>
    cases w with
    | nil => simp [← hk,arrivalWords]
    | cons a w =>
      have := hw a (by simp)
      rw [List.sum_cons] at hb
      omega
  | succ b ih =>
    cases w with
    | nil => simp [← hk,arrivalWords]
    | cons a w =>
      have ha := hw a (by simp)
      have ht : ∀ u ∈ w, 0 < u := fun u hu => hw u (List.mem_cons_of_mem _ hu)
      rw [List.sum_cons] at hb
      rw [← hk,List.length_cons,arrivalWords]
      by_cases he : a = 1
      · subst a
        exact mem_union_left _ (mem_image.mpr ⟨w,ih ht rfl (by omega),rfl⟩)
      · refine mem_union_right _ (mem_image.mpr ⟨(a-1)::w,ih ?_ rfl ?_,?_⟩)
        · intro u hu
          rcases List.mem_cons.mp hu with rfl|hu
          · omega
          · exact ht _ hu
        · rw [List.sum_cons]; omega
        · simp [raiseHead,Nat.sub_add_cancel ha]

theorem arrivalWords_card (b k : ℕ) : (arrivalWords b k).card * 2^k ≤ 3^b := by
  induction b generalizing k with
  | zero => cases k <;> simp [arrivalWords]
  | succ b ih =>
    cases k with
    | zero => simpa [arrivalWords] using (show 1 ≤ 3^(b+1) by exact Nat.one_le_pow _ _ (by decide))
    | succ k =>
      rw [arrivalWords]
      refine (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le))).trans ?_
      rw [add_mul,pow_succ 3]
      have hl := ih k
      have hr := ih (k+1)
      rw [pow_succ] at hr ⊢
      rw [← mul_assoc,← mul_assoc]
      rw [← mul_assoc] at hr
      omega

end FormalDerivativeCollatz
