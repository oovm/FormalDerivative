import FormalDerivativeSzpiro.MarkedAlternatives
import Mathlib.RingTheory.Polynomial.Wronskian

/-! A single pair of scalar polynomials is required to match many
different ratios. The same Wronskian detects every prescribed jet. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial Finset
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype ι]

theorem ratio_wronskian (A B : K[X]) (r : K) :
    wronskian (A - C r * B) B = wronskian A B := by
  simp only [wronskian, map_sub, derivative_mul, derivative_C]
  ring

theorem match_wronskian {A B : K[X]} {z r : K} {m : ℕ}
    (h : (X - C z)^m ∣ A - C r * B) :
    (X - C z)^(m-1) ∣ wronskian A B := by
  rw [← ratio_wronskian A B r, wronskian]
  exact dvd_sub (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le m 1)).trans h) _)
    (dvd_mul_of_dvd_left (pow_sub_one_dvd_derivative_of_pow_dvd h) _)

theorem match_degree {A B : K[X]} {z r : ι → K} {m : ι → ℕ}
    (hz : Function.Injective z)
    (h : ∀ i, (X - C (z i))^(m i) ∣ A - C (r i) * B)
    (hw : wronskian A B ≠ 0) :
    (∑ i, (m i - 1)) < A.natDegree + B.natDegree := by
  let n := fun i => m i - 1
  have hd : contactPoly z n ∣ wronskian A B := by
    unfold contactPoly
    refine Fintype.prod_dvd_of_coprime ?_ fun i => match_wronskian (h i)
    intro i j hij
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hz.ne hij)).isUnit).pow
  obtain ⟨hm,he⟩ := contact_degree z n
  exact he.symm.trans_lt ((hm.natDegree_le_of_dvd hw hd).trans_lt (natDegree_wronskian_lt_add hw))

/-- A flat quotient cannot meet a nonzero target and vary in
characteristic zero. No coprimality of the original pair is required. -/
theorem flat_target [CharZero K] {A B : K[X]} {z r : K}
    (hw : wronskian A B = 0) (hb : eval z B ≠ 0)
    (he : eval z (A - C r * B) = 0) : A = C r * B := by
  by_contra h
  have hd : A - C r * B ∣ derivative (A - C r * B) * B := by
    have h' := (ratio_wronskian A B r).trans hw
    rw [wronskian, sub_eq_zero] at h'
    exact ⟨derivative B, h'.symm⟩
  exact hb (isRoot_of_isRoot_of_dvd_derivative_mul (sub_ne_zero.mpr h) hd he)

/-- At most the target can avoid the full multiplicity cost when the
quotient is constant. The other nodes still constrain B itself. -/
theorem matching_budget [CharZero K] {A B : K[X]} {z r : ι → K} {m : ι → ℕ}
    (hz : Function.Injective z) (hr : Function.Injective r)
    (h : ∀ i, (X - C (z i))^(m i) ∣ A - C (r i) * B)
    (j : ι) (hj : 0 < m j) (hb : eval (z j) B ≠ 0) :
    (∑ i, (m i - 1)) < A.natDegree + B.natDegree ∨
      (∑ i, if i = j then 0 else m i) ≤ B.natDegree := by
  by_cases hw : wronskian A B = 0
  · right
    have hroot := dvd_iff_isRoot.mp ((dvd_pow_self (X - C (z j)) hj.ne').trans (h j))
    have hA := flat_target hw hb hroot
    let n := fun i => if i = j then 0 else m i
    have hd : contactPoly z n ∣ B := by
      unfold contactPoly
      refine Fintype.prod_dvd_of_coprime ?_ ?_
      · intro i k hik
        exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hz.ne hik)).isUnit).pow
      intro i
      by_cases he : i = j
      · simp [n,he]
      · have hi := h i
        rw [hA, ← sub_mul, ← map_sub] at hi
        have hu : IsUnit (C (r j - r i)) :=
          (sub_ne_zero.mpr (hr.ne (Ne.symm he))).isUnit.map C
        simpa only [n, ite_eq_right he] using (hu.dvd_mul_left.mp hi)
    have hB : B ≠ 0 := fun he => hb (by rw [he, eval_zero])
    obtain ⟨hm,he⟩ := contact_degree z n
    exact he.symm.trans_le (hm.natDegree_le_of_dvd hB hd)
  · exact Or.inl (match_degree hz h hw)

end FormalDerivative.Szpiro.FieldProfile.Line
