import FormalDerivativeSzpiro.MarkedFreeExact

/-! Two prescribed values remove one degree from each column. No
division by a polynomial value is needed, even at a common zero. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial

variable {K : Type*} [Field K]

def crossStep (u v a b z r : K) : K := (r-a)/(r-b) * ((z-v)/(z-u))

theorem free_pair_step {P Q : K[X]} {d : ℕ} {u v a b : K}
    (hp : P.natDegree ≤ d+1) (hq : Q.natDegree ≤ d+1)
    (hu : P.eval u = a * Q.eval u) (hv : P.eval v = b * Q.eval v) (hab : a ≠ b) :
    ∃ A B : K[X], A.natDegree ≤ d ∧ B.natDegree ≤ d ∧
      (∀ z r : K, z ≠ u → r ≠ b → P.eval z = r * Q.eval z →
        A.eval z = crossStep u v a b z r * B.eval z) ∧
      (A = 0 → B = 0 → P = 0 ∧ Q = 0) := by
  have cut (w c : K) (h : P.eval w = c * Q.eval w) :
      ∃ A : K[X], A.natDegree ≤ d ∧ (X-C w)*A = P-C c*Q := by
    refine ⟨(P-C c*Q) /ₘ (X-C w), ?_, mul_divByMonic_eq_iff_isRoot.mpr ?_⟩
    · rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
      have hdeg := (natDegree_sub_le P (C c*Q)).trans
        (max_le hp ((natDegree_C_mul_le _ _).trans hq))
      omega
    · simp [IsRoot, h]
  obtain ⟨A,hA,eA⟩ := cut u a hu
  obtain ⟨B,hB,eB⟩ := cut v b hv
  refine ⟨A,B,hA,hB,?_,?_⟩
  · intro z r hzu hrb he
    have ea := congrArg (eval z) eA
    have eb := congrArg (eval z) eB
    simp only [eval_mul,eval_sub,eval_X,eval_C,he,← sub_mul] at ea eb
    unfold crossStep
    have h₁ := sub_ne_zero.mpr hzu
    have h₂ := sub_ne_zero.mpr hrb
    field_simp
    linear_combination (r-b) * ea - (r-a) * eb
  · intro h₁ h₂
    rw [h₁,mul_zero,eq_comm,sub_eq_zero] at eA
    rw [h₂,mul_zero,eq_comm,sub_eq_zero] at eB
    have hq0 := mul_left_cancel₀ (sub_ne_zero.mpr (C_injective.ne hab))
      (show (C a - C b)*Q = (C a - C b)*0 by rw [sub_mul,← eA,← eB,sub_self,mul_zero])
    exact ⟨by rw [eA,hq0,mul_zero],hq0⟩

end FormalDerivative.Szpiro.FieldProfile.Line
