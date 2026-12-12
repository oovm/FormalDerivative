import FormalDerivativeSzpiro.MarkedSlotGhost
import FormalDerivativeSzpiro.MarkedSlotShift

/-! Lift only the constant Witt vector. The polynomial variables
survive coefficient reduction exactly; no division takes place mod p. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial

variable {I : Type*} {p : ℕ} [Fact p.Prime] {d : ℕ → ℕ}

theorem slot_shift_variable (hd : ∀ i j, i ≤ j → d i * p^(j-i) ≤ d j)
    (c : I → WittVector p (ZMod p)) (i : I × ℕ) :
    slotCap (fun a : I × ℕ => d a.2) (d i.2) (slotShift c (X i)) := by
  let A : WittVector p (MvPolynomial (I × ℕ) ℤ) :=
    WittVector.mk p (fun k => C (((c i.1).coeff k).val : ℤ))
  let B : WittVector p (MvPolynomial (I × ℕ) ℤ) :=
    WittVector.mk p (fun k => X (i.1,k))
  let g := Int.castRingHom (ZMod p)
  let f : MvPolynomial (I × ℕ) ℤ →+* MvPolynomial (I × ℕ) (ZMod p) := map g
  have ha : WittVector.map f A = WittVector.map C (c i.1) := by
    apply WittVector.ext
    intro k
    rw [WittVector.map_coeff,WittVector.map_coeff]
    change map g (C (((c i.1).coeff k).val : ℤ)) = _
    rw [map_C,map_natCast,ZMod.natCast_zmod_val]
  have hb : WittVector.map f B = WittVector.mk p (fun k => X (i.1,k)) := by
    apply WittVector.ext
    intro k
    rw [WittVector.map_coeff]
    exact map_X g (i.1,k)
  have h := slot_ghost_add (A := A) (B := B) (w := fun a : I × ℕ => d a.2) hd
    (fun k => slotCap.const _) (fun k => slotCap.var (i.1,k)) i.2
  rw [slotShift,eval₂Hom_X',← ha,← hb,← map_add,WittVector.map_coeff]
  exact fun a hmem => h a (support_map_subset g _ hmem)

end FormalDerivative.Szpiro.FieldProfile.Line
