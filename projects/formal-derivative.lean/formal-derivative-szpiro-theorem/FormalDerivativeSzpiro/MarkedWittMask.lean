import FormalDerivativeSzpiro.MarkedWittSilent
import Mathlib.LinearAlgebra.Lagrange

/-! A single first-slot polynomial can isolate a target. Its degree
is optimal among masks which vanish to full order at all other nodes. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Type*} [Fintype J] {z : J → ZMod p}

noncomputable def targetMask (z : J → ZMod p) (t : J) (s : ℕ) : (ZMod p)[X] :=
  (Lagrange.basis univ z t)^(p^s)

theorem target_mask_degree (hz : Function.Injective z) (t : J) (s : ℕ) :
    (targetMask z t s).natDegree = (Fintype.card J - 1) * p^s := by
  rw [targetMask, natDegree_pow, Lagrange.natDegree_basis hz.injOn (mem_univ t),
    card_univ, Nat.mul_comm]

theorem target_mask_contact (hz : Function.Injective z) (t j : J) (s : ℕ) :
    (X - C (z j))^(p^s) ∣ targetMask z t s - (if j = t then 1 else 0) := by
  by_cases he : j = t
  · subst j
    have h : X - C (z t) ∣ Lagrange.basis univ z t - 1 := by
      rw [dvd_iff_isRoot, IsRoot, eval_sub, Lagrange.eval_basis_self hz.injOn (mem_univ t),
        eval_one, sub_self]
    have hh := pow_dvd_pow_of_dvd h (p^s)
    conv_rhs at hh => rw [sub_pow_expChar_pow, one_pow]
    rw [ite_eq_left (show t = t from rfl)]
    exact hh
  · have h : X - C (z j) ∣ Lagrange.basis univ z t :=
      dvd_iff_isRoot.mpr (Lagrange.eval_basis_of_ne (Ne.symm he) (mem_univ j))
    rw [ite_eq_right he, sub_zero, targetMask]
    exact pow_dvd_pow_of_dvd h _

theorem target_mask_minimum (hz : Function.Injective z) (t : J) (q : ℕ)
    {F : (ZMod p)[X]} (ht : eval (z t) F ≠ 0)
    (h : ∀ j, j ≠ t → (X - C (z j))^q ∣ F) :
    (Fintype.card J - 1)*q ≤ F.natDegree := by
  let m : J → ℕ := fun j => if j = t then 0 else q
  have hd : contactPoly z m ∣ F := by
    unfold contactPoly
    refine Fintype.prod_dvd_of_coprime ?_ ?_
    · intro i j hij
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hz.ne hij)).isUnit).pow
    intro j
    by_cases hj : j = t
    · simp [m,hj]
    · simpa only [m,ite_eq_right hj] using h j hj
  obtain ⟨hm,he⟩ := contact_degree z m
  have hn : F ≠ 0 := fun hf => ht (by rw [hf,eval_zero])
  have hs : ∑ j, m j = (Fintype.card J - 1)*q := by
    rw [← sum_erase_add _ _ (mem_univ t)]
    have heq : ∑ j ∈ univ.erase t, m j = ∑ _j ∈ univ.erase t, q :=
      sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
    rw [heq, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ]
    simp [m]
  exact (he.trans hs).symm.trans_le (hm.natDegree_le_of_dvd hn hd)

end FormalDerivative.Szpiro.FieldProfile.Line
