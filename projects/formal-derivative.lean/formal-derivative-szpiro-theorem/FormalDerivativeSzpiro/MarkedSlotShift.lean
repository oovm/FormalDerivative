import FormalDerivativeSzpiro.MarkedSlotCost

/-! Read all Witt slots in the same polynomial ring. The increment
is a Witt difference; in particular its higher slots include carries. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial

variable {I K : Type*} [Field K] {p : ℕ} [Fact p.Prime]

noncomputable def slotShift (c : I → WittVector p K) :
    MvPolynomial (I × ℕ) K →+* MvPolynomial (I × ℕ) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i =>
    (WittVector.map MvPolynomial.C (c i.1) +
      WittVector.mk p (fun j => MvPolynomial.X (i.1,j))).coeff i.2

noncomputable def slotRead (a : I → WittVector p K[X]) :
    MvPolynomial (I × ℕ) K →+* K[X] :=
  MvPolynomial.eval₂Hom C fun i => (a i.1).coeff i.2

theorem slot_shift_read (a : I → WittVector p K[X]) (c : I → WittVector p K)
    (F : MvPolynomial (I × ℕ) K) :
    slotRead (fun i => a i - WittVector.map C (c i)) (slotShift c F) = slotRead a F := by
  let b := fun i => a i - WittVector.map C (c i)
  have hc (i : I) : WittVector.map (slotRead b) (WittVector.map MvPolynomial.C (c i)) =
      WittVector.map C (c i) := by
    apply WittVector.ext
    intro j
    simp only [WittVector.map_coeff,slotRead,MvPolynomial.eval₂Hom_C]
  have hx (i : I) : WittVector.map (slotRead b)
      (WittVector.mk p (fun j => MvPolynomial.X (i,j))) = b i := by
    apply WittVector.ext
    intro j
    rw [WittVector.map_coeff,WittVector.coeff_mk,slotRead,MvPolynomial.eval₂Hom_X']
  have he : (slotRead b).comp (slotShift c) = slotRead a := by
    ext r i
    · simp only [RingHom.comp_apply,slotShift,slotRead,MvPolynomial.eval₂Hom_C]
    · rw [RingHom.comp_apply,slotShift,MvPolynomial.eval₂Hom_X',← WittVector.map_coeff,
        map_add,hc,hx]
      simp [b,slotRead]
  exact DFunLike.congr_fun he F

theorem slot_shift_contact {a : I → WittVector p K[X]} {c : I → WittVector p K}
    {z : K} (ha : ∀ i, WittVector.map (evalRingHom z) (a i) = c i)
    {R L m : ℕ} {F : MvPolynomial (I × ℕ) K}
    (hF : slotHigh (fun i => p^i.2) R (slotShift c F))
    (hl : slotLossCap (fun i => p^i.2) R L (slotShift c F)) (hm : L + m ≤ R+1) :
    (X-C z)^m ∣ slotRead a F := by
  rw [← slot_shift_read a c]
  refine slot_curve_contact (fun i => Nat.succ_le_of_lt (pow_pos (Fact.out : Nat.Prime p).pos _))
    hF hl hm ?_
  intro i
  change (evalRingHom z) ((a i.1 - WittVector.map C (c i.1)).coeff i.2) = 0
  have h : WittVector.map (evalRingHom z) (WittVector.map C (c i.1)) = c i.1 := by
    apply WittVector.ext
    intro j
    rw [WittVector.map_coeff,WittVector.map_coeff,coe_evalRingHom,eval_C]
  rw [← WittVector.map_coeff,map_sub,ha,h,sub_self,WittVector.zero_coeff]

end FormalDerivative.Szpiro.FieldProfile.Line
