import FormalDerivativeSzpiro.MarkedWittMask

/-! Extend a left inverse at the target to one matrix for the entire
batch. Only the first variable is used; the degree pays for every node. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J I R L : Type*} [Fintype J] {z : J → ZMod p}

noncomputable def batchMask (z : J → ZMod p) (t : J) (s : ℕ) (D : Matrix R I (ZMod p)) :=
  targetMask z t s • D.map (C : ZMod p →+* (ZMod p)[X])

theorem batch_mask_degree (hz : Function.Injective z) (t : J) (s : ℕ)
    (D : Matrix R I (ZMod p)) (r : R) (i : I) :
    (batchMask z t s D r i).natDegree ≤ (Fintype.card J - 1) * p^s := by
  rw [batchMask, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, mul_comm]
  exact (natDegree_C_mul_le _ _).trans (target_mask_degree hz t s).le

theorem batch_mask_outputs [Fintype I] [DecidableEq R] (hz : Function.Injective z)
    (t : J) (s : ℕ) {D : Matrix R I (ZMod p)} (P : J → L → Matrix I R (ZMod p))
    (hD : ∀ l, D * P t l = 1) (j : J) (l : L) (r c : R) :
    (X - C (z j))^(p^s) ∣
      (batchMask z t s D * (P j l).map C) r c -
        (if j = t then (1 : Matrix R R (ZMod p)[X]) r c else 0) := by
  rw [batchMask, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← RingHom.map_matrix_mul]
  have hh := target_mask_contact hz t j s
  by_cases he : j = t
  · subst j
    rw [ite_eq_left (show t = t from rfl)] at hh ⊢
    rw [hD l, Matrix.one_apply, Matrix.one_apply, apply_ite C, map_one, map_zero]
    split
    · rwa [mul_one]
    · simp
  · rw [ite_eq_right he, sub_zero] at hh ⊢
    exact dvd_mul_of_dvd_left hh _

theorem batch_mask_pure (t : J) (s : ℕ) (D : Matrix R I (ZMod p))
    {m : ℕ} (hm : 0 < m) :
    pureMatrix m ((batchMask z t s D).map C) = 0 := by
  ext r i
  simp [pureMatrix, coeff_C, hm.ne']

end FormalDerivative.Szpiro.FieldProfile.Line
