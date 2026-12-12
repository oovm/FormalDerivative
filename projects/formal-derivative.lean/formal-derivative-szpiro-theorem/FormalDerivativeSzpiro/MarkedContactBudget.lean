import FormalDerivativeSzpiro.MarkedContact

/-! Sharp cost of imposing vanishing only at the separated nodes.
The bound holds over nontrivial rings, including finite local quotients. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial Finset
open scoped Classical

variable {ι A : Type*} [CommRing A] [Fintype ι]

theorem contact_dvd_iff {y : ι → A} (hy : ∀ i j, i ≠ j → IsUnit (y i - y j))
    (m : ι → ℕ) (p : A[X]) :
    contactPoly y m ∣ p ↔ ∀ i, ∀ k < m i, eval (y i) (hasseDeriv k p) = 0 := by
  have one (i : ι) : (X - C (y i)) ^ m i ∣ p ↔
      ∀ k < m i, eval (y i) (hasseDeriv k p) = 0 := by
    rw [X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]
    simp only [taylor_coeff]
  constructor
  · intro h i
    exact (one i).mp ((dvd_prod_of_mem (fun j => (X - C (y j)) ^ m j) (mem_univ i)).trans h)
  · intro h
    unfold contactPoly
    refine Fintype.prod_dvd_of_coprime ?_ fun i => (one i).mpr (h i)
    intro i j hij
    exact (isCoprime_X_sub_C_of_isUnit_sub (hy i j hij)).pow

variable [Nontrivial A]

theorem contact_degree (y : ι → A) (m : ι → ℕ) :
    (contactPoly y m).Monic ∧ (contactPoly y m).natDegree = ∑ i, m i := by
  have hm (i : ι) (_ : i ∈ (univ : Finset ι)) := (monic_X_sub_C (y i)).pow (m i)
  unfold contactPoly
  refine ⟨monic_prod_of_monic _ _ hm, ?_⟩
  rw [natDegree_prod_of_monic _ _ hm]
  refine sum_congr rfl fun i _ => ?_
  rw [(monic_X_sub_C (y i)).natDegree_pow, natDegree_X_sub_C, mul_one]

/-- Prescribing jets alone costs precisely their total length, regardless
of how far the projective heights of the original points were separated. -/
theorem contact_budget_iff {y : ι → A} (hy : ∀ i j, i ≠ j → IsUnit (y i - y j))
    (m : ι → ℕ) (d : ℕ) :
    (∃ p : A[X], p ≠ 0 ∧ p.natDegree ≤ d ∧
      ∀ i, ∀ k < m i, eval (y i) (hasseDeriv k p) = 0) ↔ ∑ i, m i ≤ d := by
  obtain ⟨hm, hd⟩ := contact_degree y m
  constructor
  · rintro ⟨p, hp, hdeg, hvan⟩
    rw [← hd]
    exact (hm.natDegree_le_of_dvd hp ((contact_dvd_iff hy m p).mpr hvan)).trans hdeg
  · intro h
    exact ⟨contactPoly y m, hm.ne_zero, hd.le.trans h, (contact_dvd_iff hy m _).mp dvd_rfl⟩

end FormalDerivative.Szpiro.FieldProfile.Line
