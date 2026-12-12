import FormalDerivativeSzpiro.MarkedWittSlope

/-! A contact with a Witt point is measured after subtraction in the
Witt ring. All such contacts consume zeros of a single differential. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

theorem witt_slope_translate (a : WittVector p (ZMod p)[X]) (c : WittVector p (ZMod p)) :
    wittSlope (a - WittVector.map C c) = wittSlope a := by
  have hc : wittSlope (WittVector.map C c) = 0 := by
    simp [wittSlope, WittVector.map_coeff]
  have h := witt_slope_add (a - WittVector.map C c) (WittVector.map C c)
  rwa [sub_add_cancel, hc, add_zero, eq_comm] at h

def wittContact (a : WittVector p (ZMod p)[X]) (c : WittVector p (ZMod p))
    (z : ZMod p) (e : ℕ) : Prop :=
  (X - C z)^e ∣ (a - WittVector.map C c).coeff 0 ∧
    (X - C z)^(p*e) ∣ (a - WittVector.map C c).coeff 1

theorem witt_contact_order {a : WittVector p (ZMod p)[X]} {c : WittVector p (ZMod p)}
    {z : ZMod p} {e : ℕ} (h : wittContact a c z e) :
    (X - C z)^(p*e-1) ∣ wittSlope a := by
  by_cases he : e = 0
  · simp [he]
  rw [← witt_slope_translate a c, wittSlope]
  refine dvd_add (pow_sub_one_dvd_derivative_of_pow_dvd h.2) ?_
  have hp := (Fact.out : Nat.Prime p).pos
  have hn : p*e-1 = e*(p-1) + (e-1) := by
    rw [Nat.mul_sub, mul_one, Nat.mul_comm e p]
    have hle : e ≤ p*e := Nat.le_mul_of_pos_left e hp
    omega
  rw [hn, pow_add, pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd h.1 _) (pow_sub_one_dvd_derivative_of_pow_dvd h.1)

theorem witt_contact_product {J : Type*} [Fintype J]
    {a : WittVector p (ZMod p)[X]} {c : J → WittVector p (ZMod p)}
    {z : J → ZMod p} {e : J → ℕ} (hz : Function.Injective z)
    (h : ∀ j, wittContact a (c j) (z j) (e j)) :
    contactPoly z (fun j => p * e j - 1) ∣ wittSlope a := by
  unfold contactPoly
  refine Fintype.prod_dvd_of_coprime ?_ fun i => witt_contact_order (h i)
  intro i j hij
  exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hz.ne hij)).isUnit).pow

end FormalDerivative.Szpiro.FieldProfile.Line
