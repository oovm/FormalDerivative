import FormalDerivativeSzpiro.MarkedJetScale

/-! Project about the target instead of the origin: all contact ideals
descend on the original nodes and the target value survives. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial

variable {p : ℕ} [Fact p.Prime]

private noncomputable def cutLinear (p s : ℕ) [Fact p.Prime] :
    (ZMod p)[X] →ₗ[ZMod p] (ZMod p)[X] where
  toFun := contract (p^s)
  map_add' F G := by
    ext i
    simp only [coeff_contract (pow_ne_zero s (Fact.out : Nat.Prime p).ne_zero),coeff_add]
  map_smul' c F := by
    ext i
    simp only [coeff_contract (pow_ne_zero s (Fact.out : Nat.Prime p).ne_zero),
      smul_eq_C_mul,coeff_C_mul,RingHom.id_apply]

noncomputable def centerCut (z : ZMod p) (s : ℕ) : (ZMod p)[X] →ₗ[ZMod p] (ZMod p)[X] :=
  (taylor (-z)).comp ((cutLinear p s).comp (taylor z))

theorem center_value (z : ZMod p) (s : ℕ) (F : (ZMod p)[X]) :
    eval z (centerCut z s F) = eval z F := by
  have hq := pow_ne_zero s (Fact.out : Nat.Prime p).ne_zero
  change eval z (taylor (-z) (contract (p^s) (taylor z F))) = _
  rw [taylor_eval,add_neg_cancel,← coeff_zero_eq_eval_zero,coeff_contract hq,zero_mul,
    taylor_coeff_zero]

theorem center_degree {z : ZMod p} {s d : ℕ} {F : (ZMod p)[X]}
    (h : F.natDegree < (d+1)*p^s) :
    (centerCut z s F).natDegree ≤ d := by
  change (taylor (-z) (contract (p^s) (taylor z F))).natDegree ≤ d
  rw [natDegree_taylor]
  apply contract_degree_cap (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)
  rwa [natDegree_taylor]

private theorem move_contact {R : Type*} [CommRing R] {F : R[X]} {a : R}
    (z : R) {m : ℕ} (h : (X-C a)^m ∣ F) :
    (X-C (a-z))^m ∣ taylor z F := by
  obtain ⟨G,rfl⟩ := h
  rw [taylor_mul,taylor_pow,map_sub (taylor z),taylor_X,taylor_C,map_sub]
  rw [show X + C z - C a = X - (C a - C z) by ring]
  exact dvd_mul_right _ _

theorem center_contact {z a : ZMod p} {s m : ℕ} {F : (ZMod p)[X]}
    (h : (X-C a)^(m*p^s) ∣ F) :
    (X-C a)^m ∣ centerCut z s F := by
  have hd := move_contact (-z) (contract_contact (move_contact z h))
  rw [sub_neg_eq_add,sub_add_cancel] at hd
  exact hd

end FormalDerivative.Szpiro.FieldProfile.Line
