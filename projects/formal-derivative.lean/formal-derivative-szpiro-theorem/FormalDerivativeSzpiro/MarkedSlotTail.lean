import FormalDerivativeSzpiro.MarkedSlotSource

/-! Weight, excess and every upper tail are controlled by the same
source. The global filtration is invariant because translation is invertible. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial

variable {I : Type*} {p : ℕ} [Fact p.Prime] {c : I → WittVector p (ZMod p)}
variable {F : MvPolynomial (I × ℕ) (ZMod p)}

def slotTail (p k : ℕ) (a : I × ℕ →₀ ℕ) : ℕ :=
  slotCost (fun i => if k ≤ i.2 then p^i.2 else 0) a

theorem slot_source_bounds {b : I × ℕ →₀ ℕ} (hb : b ∈ (slotShift c F).support) :
    ∃ a ∈ F.support, b ∈ (slotShift c (monomial a (F.coeff a))).support ∧
      slotCost (fun i => p^i.2) b ≤ slotCost (fun i => p^i.2) a ∧
      slotCost (fun i => p^i.2 - 1) b ≤ slotCost (fun i => p^i.2 - 1) a ∧
      ∀ k, slotTail p k b ≤ slotTail p k a := by
  obtain ⟨a,ha,hb',h⟩ := slot_shift_source hb
  refine ⟨a,ha,hb',h (fun i => p^i) ?_,h (fun i => p^i-1) ?_,fun k =>
    h (fun i => if k ≤ i then p^i else 0) ?_⟩
  · intro i j hij
    rw [← pow_add,Nat.add_sub_of_le hij]
  · intro i j hij
    rw [Nat.sub_mul,one_mul,← pow_add,Nat.add_sub_of_le hij]
    exact Nat.sub_le_sub_left (pow_pos (Fact.out : Nat.Prime p).pos _) _
  · intro i j hij
    by_cases hi : k ≤ i
    · rw [ite_eq_left hi,ite_eq_left (hi.trans hij),← pow_add,Nat.add_sub_of_le hij]
    · rw [ite_eq_right hi,zero_mul]
      exact Nat.zero_le _

private theorem slot_shift_cancel (c : I → WittVector p (ZMod p)) :
    (slotShift (-c)).comp (slotShift c) = RingHom.id _ := by
  let f := slotShift (-c)
  have hc (i : I) : WittVector.map f (WittVector.map C (c i)) = WittVector.map C (c i) := by
    apply WittVector.ext
    intro j
    simp only [WittVector.map_coeff,f,slotShift,eval₂Hom_C]
  have hx (i : I) : WittVector.map f (WittVector.mk p (fun j => X (i,j))) =
      -WittVector.map C (c i) + WittVector.mk p (fun j => X (i,j)) := by
    apply WittVector.ext
    intro j
    rw [WittVector.map_coeff,WittVector.coeff_mk]
    simp only [f,slotShift,eval₂Hom_X',Pi.neg_apply,map_neg]
  change f.comp (slotShift c) = _
  ext r i
  · simp [f,slotShift]
  · rw [RingHom.comp_apply,slotShift,eval₂Hom_X',← WittVector.map_coeff,map_add,hc,hx,
      add_neg_cancel_left]
    rfl

theorem slot_shift_cap_iff (d : ℕ → ℕ) (hd : ∀ i j, i ≤ j → d i * p^(j-i) ≤ d j)
    (D : ℕ) : slotCap (fun i => d i.2) D (slotShift c F) ↔ slotCap (fun i => d i.2) D F := by
  have forward (v : I → WittVector p (ZMod p)) (G : MvPolynomial (I × ℕ) (ZMod p))
      (hg : slotCap (fun i => d i.2) D G) : slotCap (fun i => d i.2) D (slotShift v G) := by
    intro b hb
    obtain ⟨a,ha,_,h⟩ := slot_shift_source hb
    exact (h d hd).trans (hg a ha)
  refine ⟨fun h => ?_,forward c F⟩
  have h' := forward (-c) _ h
  rwa [← RingHom.comp_apply,slot_shift_cancel,RingHom.id_apply] at h'

end FormalDerivative.Szpiro.FieldProfile.Line
