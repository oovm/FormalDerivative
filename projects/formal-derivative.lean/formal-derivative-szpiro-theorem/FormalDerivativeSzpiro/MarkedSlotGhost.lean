import FormalDerivativeSzpiro.MarkedSlotAlgebra

/-! Cancel the leading scalar in the integral ghost identity before
reducing. A common recursion handles several different slot weights. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset

variable {I : Type*} {p : ℕ} [Fact p.Prime] {w : I → ℕ} {d : ℕ → ℕ}
variable {A B : WittVector p (MvPolynomial I ℤ)}

omit [Fact p.Prime] in
private theorem slot_ghost_part (n k : ℕ) (hk : k ≤ n+1)
    (hd : ∀ i j, i ≤ j → d i * p^(j-i) ≤ d j)
    (hA : ∀ i < k, slotCap w (d i) (A.coeff i)) :
    slotCap w (d n) (∑ i ∈ range k, (p : MvPolynomial I ℤ)^i * A.coeff i ^ p^(n-i)) := by
  refine slotCap.sum _ _ fun i hi => ?_
  have hi' := mem_range.mp hi
  have hc : slotCap w 0 ((p : MvPolynomial I ℤ)^i) := by
    simpa using (slotCap.const (w := w) (D := 0) ((p:ℤ)^i))
  have h := hc.mul ((hA i hi').pow (p^(n-i)))
  rw [zero_add] at h
  exact fun a ha => (h a ha).trans (hd i n (Nat.le_of_lt_succ (hi'.trans_le hk)))

theorem slot_ghost_add (hd : ∀ i j, i ≤ j → d i * p^(j-i) ≤ d j)
    (hA : ∀ i, slotCap w (d i) (A.coeff i)) (hB : ∀ i, slotCap w (d i) (B.coeff i))
    (n : ℕ) : slotCap w (d n) ((A+B).coeff n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have cap (V : WittVector p (MvPolynomial I ℤ)) (hv : ∀ i, slotCap w (d i) (V.coeff i)) :
        slotCap w (d n) (WittVector.ghostComponent n V) := by
      rw [WittVector.ghostComponent_apply,aeval_wittPolynomial]
      exact slot_ghost_part (A := V) n (n+1) le_rfl hd (fun i _ => hv i)
    have h := ((cap A hA).add (cap B hB)).sub
      (slot_ghost_part (A := A+B) n n (Nat.le_succ _) hd ih)
    rw [← map_add,WittVector.ghostComponent_apply,aeval_wittPolynomial,sum_range_succ,
      Nat.sub_self,pow_zero,pow_one,add_sub_cancel_left] at h
    have he : (p : MvPolynomial I ℤ)^n = C ((p:ℤ)^n) := by simp
    rw [he] at h
    intro a ha
    apply h
    rw [mem_support_iff,coeff_C_mul]
    exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero))
      (mem_support_iff.mp ha)

end FormalDerivative.Szpiro.FieldProfile.Line
