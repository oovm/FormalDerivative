import FormalDerivativeSzpiro.MarkedCenterCurve
import FormalDerivativeSzpiro.MarkedSlotTail

/-! A failed loss cap detects the original row on the specified
difference column. The pairing is taken after all cancellations. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial

variable {A S I : Type*} [CommRing A] [Fintype I] {p : ℕ} [Fact p.Prime]

def centerHit (f : A →+* ZMod p) (G : I → MvPolynomial (S × ℕ) (ZMod p))
    (u : I → A) (c : S → WittVector p (ZMod p)) (R L : ℕ) : Prop :=
  ∃ a b : S × ℕ →₀ ℕ,
    (∑ i, f (u i) * (G i).coeff a) ≠ 0 ∧
    b ∈ (slotShift c (centerForm f G u)).support ∧
    b ∈ (slotShift c (monomial a (∑ i, f (u i) * (G i).coeff a))).support ∧
    (∑ i ∈ b.support, b i) + L ≤ R ∧ R < slotCost (fun i => p^i.2) b ∧
    L < slotCost (fun i => p^i.2-1) b ∧
    slotCost (fun i => p^i.2-1) b ≤ slotCost (fun i => p^i.2-1) a ∧
    ∀ k, slotTail p k b ≤ slotTail p k a

theorem center_hit_of_loss {f : A →+* ZMod p} {G : I → MvPolynomial (S × ℕ) (ZMod p)}
    {u : I → A} {c : S → WittVector p (ZMod p)} {R L : ℕ}
    (hh : slotHigh (fun i => p^i.2) R (slotShift c (centerForm f G u)))
    (hl : ¬ slotLossCap (fun i => p^i.2) R L (slotShift c (centerForm f G u))) :
    centerHit f G u c R L := by
  classical
  unfold slotLossCap at hl
  push Not at hl
  obtain ⟨b,hb,he,hx⟩ := hl
  obtain ⟨a,ha,hc,_,hE,hT⟩ := slot_source_bounds hb
  have ht : (centerForm f G u).coeff a = ∑ i, f (u i) * (G i).coeff a := by
    simp [centerForm,coeff_C_mul]
  rw [mem_support_iff,ht] at ha
  rw [ht] at hc
  exact ⟨a,b,ha,hb,hc,he,hh b hb,hx,hE,hT⟩

end FormalDerivative.Szpiro.FieldProfile.Line
