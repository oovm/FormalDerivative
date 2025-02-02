import FormalDerivativeParity.Problems.PolynomialGoldbach
import Mathlib.Algebra.Group.Irreducible.Lemmas

/-! Fixed degrees and the two residue fields of size two in the binary problem. -/

namespace FormalDerivativeParity

open Polynomial

/-- The smaller summand has prescribed degree; the target fixes the other summand. -/
def HasGoldbachAtDegree {K : Type*} [Field K] (F : K[X]) (m : ℕ) : Prop :=
  m < F.natDegree ∧ ∃ P : K[X], P.Monic ∧ P.natDegree = m ∧ Irreducible P ∧
    (F - P).Monic ∧ (F - P).natDegree = F.natDegree ∧ Irreducible (F - P)

/-- At every irreducible modulus, some residue avoids both zero and the target.
Only residue fields of size two can obstruct this pair of linear forms.
Over a field with more than two elements, nonzero constants already supply a choice. -/
def GoldbachLocallyAdmissible {K : Type*} [Field K] (F : K[X]) : Prop :=
  ∀ L : K[X], L.Monic → Irreducible L → ∃ A : K[X], ¬ L ∣ A ∧ ¬ L ∣ F - A

/-- A research target, with one threshold for all monic targets over the fixed field. -/
def FixedFieldGoldbach {K : Type*} [Field K] [Finite K] : Prop :=
  ∃ N : ℕ, ∀ F : K[X], F.Monic → N ≤ F.natDegree → GoldbachLocallyAdmissible F →
    HasGoldbachAtDegree F (F.natDegree - 1)

/-- Two distinct nonzero constants suffice in every residue field. -/
theorem locallyAdmissible_of_third_element {K : Type*} [Field K]
    (F : K[X]) {c : K} (hc : c ≠ 0) (hc' : c ≠ 1) : GoldbachLocallyAdmissible F := by
  intro L _ hL
  have avoid (a : K) (ha : a ≠ 0) : ¬ L ∣ C a :=
    fun h => hL.not_isUnit (isUnit_iff_dvd_one.mpr
      (h.trans (isUnit_iff_dvd_one.mp (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)))))
  by_cases h : L ∣ F - 1
  · refine ⟨C c, avoid c hc, fun h' => ?_⟩
    apply avoid (c - 1) (sub_ne_zero.mpr hc')
    convert dvd_sub h h' using 1 <;> simp <;> ring
  · exact ⟨1, by simpa using avoid 1 one_ne_zero, h⟩

/-- CRT admissibility over F₂ is exactly vanishing at both rational points. -/
theorem f2_locallyAdmissible_iff (F : (ZMod 2)[X]) :
    GoldbachLocallyAdmissible F ↔ ∀ x : ZMod 2, F.eval x = 0 := by
  constructor
  · intro h x
    obtain ⟨A, ha, hb⟩ := h _ (linearPoly_monic x) (linearPoly_irreducible x)
    have h₁ : A.eval x ≠ 0 := fun hr => ha (dvd_iff_isRoot.mpr hr)
    have h₂ : (F - A).eval x ≠ 0 := fun hr => hb (dvd_iff_isRoot.mpr hr)
    rw [eval_sub] at h₂
    exact (show ∀ a b : ZMod 2, a ≠ 0 → b - a ≠ 0 → b = 0 by decide) _ _ h₁ h₂
  · intro h L mL hL
    by_cases h₁ : L ∣ F - 1
    · have avoid (x : ZMod 2) : ¬ L ∣ linearPoly x := by
        intro hx
        have e := eq_of_monic_of_associated mL (linearPoly_monic x)
          (hL.associated_of_dvd (linearPoly_irreducible x) hx)
        rw [e] at h₁
        have hr : (F - 1).eval x = 0 := dvd_iff_isRoot.mp h₁
        simp [h x] at hr
      refine ⟨X, by simpa [linearPoly] using avoid 0, fun hx => avoid 1 ?_⟩
      convert dvd_sub h₁ hx using 1; simp [linearPoly]
    · exact ⟨1, fun hd => hL.not_isUnit (isUnit_iff_dvd_one.mpr hd), h₁⟩

private theorem eval_one_of_irreducible_f2 {P : (ZMod 2)[X]}
    (hP : Irreducible P) (hd : P.natDegree ≠ 1) (x : ZMod 2) : P.eval x = 1 := by
  have hn : P.eval x ≠ 0 := hP.not_isRoot_of_natDegree_ne_one hd
  exact (show ∀ v : ZMod 2, v ≠ 0 → v = 1 by decide) _ hn

/-- Both linear places must divide the sum when both primes have degree greater than one. -/
theorem f2_goldbach_two_local_zeros {P Q : (ZMod 2)[X]}
    (hP : Irreducible P) (hQ : Irreducible Q)
    (dP : 1 < P.natDegree) (dQ : 1 < Q.natDegree) (x : ZMod 2) :
    (P + Q).eval x = 0 := by
  rw [eval_add, eval_one_of_irreducible_f2 hP (by omega),
    eval_one_of_irreducible_f2 hQ (by omega)]
  decide

private theorem f2_forced_linear {P Q : (ZMod 2)[X]}
    (mP : P.Monic) (mQ : Q.Monic) (hP : Irreducible P) (hQ : Irreducible Q)
    {x : ZMod 2} (hx : (P + Q).eval x = 1) : P = linearPoly x ∨ Q = linearPoly x := by
  have root_or : ∀ a b : ZMod 2, a + b = 1 → a = 0 ∨ b = 0 := by decide
  have linear_eq (A : (ZMod 2)[X]) (hm : A.Monic) (hi : Irreducible A)
      (hr : A.eval x = 0) : A = linearPoly x :=
    (eq_of_monic_of_associated (linearPoly_monic x) hm
      ((linearPoly_irreducible x).associated_of_dvd hi (dvd_iff_isRoot.mpr hr))).symm
  rw [eval_add] at hx
  exact (root_or _ _ hx).imp (linear_eq P mP hP) (linear_eq Q mQ hQ)

/-- In ordinary notation: (T²+T+1)^k + (T+1). -/
noncomputable def f2Obstruction (k : ℕ) : (ZMod 2)[X] :=
  quadPoly 1 1 ^ k + linearPoly 1

/-- Arbitrarily high monic targets satisfying the proposed "or" condition need not
be sums even if no degree bound at all is imposed on the two primes. -/
theorem f2Obstruction_spec (k : ℕ) (hk : 2 ≤ k) :
    (f2Obstruction k).Monic ∧ (f2Obstruction k).natDegree = 2 * k ∧
    (f2Obstruction k).eval 0 = 0 ∧ (f2Obstruction k).eval 1 = 1 ∧
    ¬ ∃ P Q : (ZMod 2)[X], P.Monic ∧ Q.Monic ∧ Irreducible P ∧ Irreducible Q ∧
      f2Obstruction k = P + Q := by
  have hd : (quadPoly (1 : ZMod 2) 1 ^ k).natDegree = 2 * k := by
    rw [natDegree_pow, quadPoly_natDegree, Nat.mul_comm]
  have hlt : (linearPoly (1 : ZMod 2)).natDegree < (quadPoly (1 : ZMod 2) 1 ^ k).natDegree := by
    rw [hd, linearPoly, natDegree_X_sub_C]; omega
  have ev0 : (f2Obstruction k).eval 0 = 0 := by
    simp [f2Obstruction, quadPoly, linearPoly, show (1 + 1 : ZMod 2) = 0 by decide]
  have ev1 : (f2Obstruction k).eval 1 = 1 := by
    simp [f2Obstruction, quadPoly, linearPoly, show (1 + 1 : ZMod 2) = 0 by decide]
  refine ⟨((quadPoly_monic (1 : ZMod 2) 1).pow k).add_of_left
    (degree_lt_degree hlt), (natDegree_add_eq_left_of_natDegree_lt hlt).trans hd,
    ev0, ev1, ?_⟩
  rintro ⟨P, Q, mP, mQ, hP, hQ, hs⟩
  rw [hs] at ev1
  rcases f2_forced_linear mP mQ hP hQ ev1 with h | h
  · subst P
    rw [f2Obstruction, add_comm (linearPoly _)] at hs
    exact not_irreducible_pow (by omega : k ≠ 1) ((add_right_cancel hs).symm ▸ hQ)
  · subst Q
    exact not_irreducible_pow (by omega : k ≠ 1)
      ((add_right_cancel (show quadPoly 1 1 ^ k + linearPoly (1 : ZMod 2) =
        P + linearPoly 1 from hs)).symm ▸ hP)

end FormalDerivativeParity
