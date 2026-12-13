module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

public section

/-! Integral exclusion of simultaneous torsion for the two summands of one.
Reduction at the first prime degree makes the resultant a signed unit. -/
namespace FormalDerivativeElementary
open Polynomial
set_option autoImplicit false

noncomputable def complementResultant (p m : ℕ) : ℤ :=
  resultant ((X : ℤ[X])^p-1) ((1-X)^m-1) p m

private theorem complement_degree {R : Type*} [CommRing R] [Nontrivial R] (m : ℕ) :
    ((1-X : R[X])^m-1).natDegree ≤ m := by
  have h : (1-X : R[X]).natDegree ≤ 1 :=
    by apply (natDegree_sub_le _ _).trans; simp
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  exact (natDegree_pow_le.trans (Nat.mul_le_mul_left m h)).trans (by simp)

theorem complementResultant_mod {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    (complementResultant p m : ZMod p) = (-1 : ZMod p)^p := by
  let _ : Fact p.Prime := ⟨hp⟩
  change (Int.castRingHom (ZMod p)) (complementResultant p m) = _
  rw [complementResultant,← resultant_map_map]
  rw [Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one,
    Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,map_X]
  have he : (X : (ZMod p)[X])^p - 1 = (X-C 1)^p := by
    rw [sub_pow_char,C_1,one_pow]
  rw [he,resultant_X_sub_C_pow_left _ _ _ _ (complement_degree m)]
  simp [zero_pow hm.ne']

theorem complementResultant_ne_zero {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    complementResultant p m ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro h
  have he := complementResultant_mod hp hm
  rw [h,Int.cast_zero] at he
  exact (pow_ne_zero p (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0))) he.symm

theorem complementResultant_certificate {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ∃ a b : ℤ[X], (X^p-1)*a + ((1-X)^m-1)*b = C (complementResultant p m) := by
  have hd : ((X : ℤ[X])^p-1).natDegree ≤ p :=
    by apply (natDegree_sub_le _ _).trans; simp
  obtain ⟨a,b,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant _ _ hd (complement_degree m)
    (Or.inl hp.ne')
  exact ⟨a,b,he⟩

end FormalDerivativeElementary
