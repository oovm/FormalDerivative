import FormalDerivativeSzpiro.MarkedPointSlots
import FormalDerivativeSzpiro.MarkedSlotIdeal

/-! Pull back a translated Witt polynomial to the ordinary point ideal.
The subtraction is Witt subtraction, including all carries. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial

variable {I J K : Type*} [Field K] {p : ℕ} [Fact p.Prime]

noncomputable def pointRead (a : I → WittVector p (MvPolynomial J K)) :
    MvPolynomial (I × ℕ) K →+* MvPolynomial J K :=
  MvPolynomial.eval₂Hom C fun i => (a i.1).coeff i.2

theorem point_shift_read (a : I → WittVector p (MvPolynomial J K)) (c : I → WittVector p K)
    (F : MvPolynomial (I × ℕ) K) :
    pointRead (fun i => a i - WittVector.map C (c i)) (slotShift c F) = pointRead a F := by
  let b := fun i => a i - WittVector.map C (c i)
  have hc (i : I) : WittVector.map (pointRead b) (WittVector.map MvPolynomial.C (c i)) =
      WittVector.map C (c i) := by
    apply WittVector.ext
    intro j
    simp only [WittVector.map_coeff,pointRead,MvPolynomial.eval₂Hom_C]
  have hx (i : I) : WittVector.map (pointRead b)
      (WittVector.mk p (fun j => MvPolynomial.X (i,j))) = b i := by
    apply WittVector.ext
    intro j
    rw [WittVector.map_coeff,WittVector.coeff_mk,pointRead,MvPolynomial.eval₂Hom_X']
  have he : (pointRead b).comp (slotShift c) = pointRead a := by
    ext r i
    · simp only [RingHom.comp_apply,slotShift,pointRead,MvPolynomial.eval₂Hom_C]
    · rw [RingHom.comp_apply,slotShift,MvPolynomial.eval₂Hom_X',← WittVector.map_coeff,
        map_add,hc,hx]
      simp [b,pointRead]
  exact DFunLike.congr_fun he F


variable {a : I → WittVector p (MvPolynomial J K)} {c : I → WittVector p K}
variable {z : J → K} {F : MvPolynomial (I × ℕ) K}

theorem point_shift_contact (ha : ∀ i, WittVector.map (eval z) (a i) = c i)
    {R L m : ℕ} (hF : slotHigh (fun i => p^i.2) R (slotShift c F))
    (hl : slotLossCap (fun i => p^i.2) R L (slotShift c F)) (hm : L + m ≤ R+1) :
    pointRead a F ∈ (RingHom.ker (eval z)) ^ m := by
  rw [← point_shift_read a c]
  refine slot_ideal_contact (fun i => Nat.succ_le_of_lt (pow_pos (Fact.out : Nat.Prime p).pos _))
    hF hl hm C ?_
  intro i
  rw [RingHom.mem_ker]
  have h : WittVector.map (eval z) (WittVector.map C (c i.1)) = c i.1 := by
    apply WittVector.ext
    intro j
    rw [WittVector.map_coeff,WittVector.map_coeff,eval_C]
  rw [← WittVector.map_coeff,map_sub,ha,h,sub_self,WittVector.zero_coeff]

theorem point_shift_value (ha : ∀ i, WittVector.map (eval z) (a i) = c i)
    {r : K} (hF : slotHigh (fun i => p^i.2) 0 (slotShift c (F - C r))) :
    eval z (pointRead a F) = r := by
  have hl : slotLossCap (fun i => p^i.2) 0 0 (slotShift c (F - C r)) := by
    intro b _ he
    have hz : ∑ i ∈ b.support, b i = 0 := by omega
    have hb : b = 0 := by
      ext i
      by_cases hi : i ∈ b.support
      · exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i hi
      · exact Finsupp.notMem_support_iff.mp hi
    simp [hb,slotCost]
  have hc := point_shift_contact (m := 1) ha hF hl le_rfl
  rw [pow_one,RingHom.mem_ker,map_sub,map_sub,sub_eq_zero] at hc
  simpa only [pointRead,eval₂Hom_C,eval_C] using hc

end FormalDerivative.Szpiro.FieldProfile.Line
