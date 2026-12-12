import FormalDerivativeSzpiro.MarkedWittTail

/-! Use the ordinary polynomial in the two increments *after* Witt
translation. The pure second-coordinate coefficient is tested before
restriction, independently of the parametrizing curve. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial
variable {K : Type*} [Field K] {p m q : ℕ} {z : K} {U V : K[X]} {F : K[X][X]}

def faceWeight (p m : ℕ) (F : K[X][X]) : Prop :=
  ∀ i < m, (X : K[X])^(p*(m-i)) ∣ F.coeff i

noncomputable def faceRead (F : K[X][X]) (U V : K[X]) : K[X] :=
  eval V (F.map (compRingHom U))

theorem face_coeff_order (hw : faceWeight p m F) (hu : (X - C z)^q ∣ U)
    (i : ℕ) (hi : i < m) :
    (X - C z)^(p*q*(m-i)) ∣ (F.map (compRingHom U)).coeff i := by
  have he : p*q*(m-i) = q*(p*(m-i)) := by ring
  rw [coeff_map, he, pow_mul]
  apply (pow_dvd_pow_of_dvd hu (p*(m-i))).trans
  have hd := map_dvd (compRingHom U) (hw i hi)
  rw [map_pow, coe_compRingHom_apply, X_comp] at hd
  exact hd

theorem face_contact_iff (hm : 0 < m) (hq : 0 < q)
    (hw : faceWeight p m F) (ha : eval 0 (F.coeff m) ≠ 0)
    (hu : (X - C z)^q ∣ U) (hv : eval z V = 0) :
    (X - C z)^(p*q*m) ∣ faceRead F U V ↔ (X - C z)^(p*q) ∣ V := by
  have hz : eval z U = 0 := dvd_iff_isRoot.mp
    ((dvd_pow_self (X - C z) hq.ne').trans hu)
  have hb := face_coeff_order hw hu
  unfold faceRead
  constructor
  · refine contact_eval_detect hm hv ?_ hb
    rw [coeff_map, coe_compRingHom_apply, eval_comp, hz]
    exact ha
  · intro hV
    obtain ⟨H,he,_⟩ := contact_tail (F.map (compRingHom U)) m hv
    rw [he]
    refine dvd_add (Finset.dvd_sum fun i hi => ?_) ?_
    · have hi' := Finset.mem_range.mp hi
      have hpow := mul_dvd_mul (hb i hi') (pow_dvd_pow_of_dvd hV i)
      rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hi'.le] at hpow
      exact hpow
    · rw [pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hV m) _

end FormalDerivative.Szpiro.FieldProfile.Line
