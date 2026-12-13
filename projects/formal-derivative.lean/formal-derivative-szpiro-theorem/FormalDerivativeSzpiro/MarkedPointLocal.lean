import FormalDerivativeSzpiro.MarkedPointOrder

/-! The point ideal filtration is exactly the total order filtration
after translation. No division by factorials is needed. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical

variable {V K : Type*} [Field K] {P : MvPolynomial V K} {d m : ℕ}

theorem point_translate_cancel (z : V → K) (P : MvPolynomial V K) :
    pointTranslate z (pointTranslate (-z) P) = P := by
  have h : (pointTranslate z).comp (pointTranslate (-z)) = RingHom.id _ := by
    ext r i
    · simp [pointTranslate]
    · simp [pointTranslate]
  exact DFunLike.congr_fun h P

theorem point_translate_cap (z : V → K) (h : slotCap (fun _ => 1) d P) :
    slotCap (fun _ => 1) d (pointTranslate z P) := by
  apply h.substitute
  intro i
  exact (slotCap.var (w := fun _ => 1) i).add (slotCap.const _)

theorem point_order_iff (z : V → K) :
    P ∈ (RingHom.ker (eval z)) ^ m ↔
      ∀ a ∈ (pointTranslate z P).support, m ≤ a.degree := by
  refine ⟨point_ideal_order,fun h => ?_⟩
  cases m with
  | zero => simp
  | succ m =>
    have hh : slotHigh (fun _ => 1) m (pointTranslate z P) := by
      intro a ha
      simpa only [slotCost,one_mul,Finsupp.degree_apply] using Nat.lt_of_succ_le (h a ha)
    have hl : slotLossCap (fun _ => 1) m 0 (pointTranslate z P) := by
      intro a _ _
      simp [slotCost]
    have he : pointTranslate (-z) (pointTranslate z P) = P := by
      simpa only [neg_neg] using point_translate_cancel (-z) P
    rw [← he]
    apply slot_ideal_contact (fun _ => le_rfl) hh hl (by omega)
    intro i
    simp [RingHom.mem_ker]

end FormalDerivative.Szpiro.FieldProfile.Line
