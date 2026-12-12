import FormalDerivativeSzpiro.MarkedWittRoot
import Mathlib.Algebra.Order.Floor.Div

/-! An arbitrary contact descends to two different orders. They have
the original weight ratio precisely on a p-divisible scale. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial

variable {p : ℕ} [Fact p.Prime] {a : WittVector p (ZMod p)[X]}

theorem witt_expand_order (P : (ZMod p)[X]) (z : ZMod p) (e : ℕ) :
    (X - C z)^e ∣ expand (ZMod p) p P ↔ (X - C z)^(e ⌈/⌉ p) ∣ P := by
  by_cases hP : P = 0
  · simp [hP]
  have hp := (Fact.out : Nat.Prime p).pos
  rw [← le_rootMultiplicity_iff ((expand_ne_zero hp).mpr hP),
    ← le_rootMultiplicity_iff hP, rootMultiplicity_expand, ZMod.pow_card,
    ceilDiv_le_iff_le_mul hp]

theorem witt_root_orders (h : wittSlope a = 0) (c : WittVector p (ZMod p))
    (z : ZMod p) (e : ℕ) :
    wittContact a c z e ↔
      (X - C z)^(e ⌈/⌉ p) ∣ (wittRoot a - WittVector.map C c).coeff 0 ∧
      (X - C z)^e ∣ (wittRoot a - WittVector.map C c).coeff 1 := by
  have hp := (Fact.out : Nat.Prime p).pos
  have he : p * e ⌈/⌉ p = e := smul_ceilDiv hp e
  rw [wittContact, ← witt_root_translate h c 0 (by decide),
    ← witt_root_translate h c 1 (by decide), witt_expand_order, witt_expand_order, he]

theorem witt_root_contact (h : wittSlope a = 0) (c : WittVector p (ZMod p))
    (z : ZMod p) (e : ℕ) :
    wittContact a c z (p * e) ↔ wittContact (wittRoot a) c z e := by
  have he : p * e ⌈/⌉ p = e := smul_ceilDiv (Fact.out : Nat.Prime p).pos e
  rw [witt_root_orders h, he]
  rfl

end FormalDerivative.Szpiro.FieldProfile.Line
