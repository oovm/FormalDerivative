import FormalDerivativeSzpiro.MarkedPointRow

/-! The local order in the evaluation ideal gives the vanishing of
all low total degree Hasse coefficients, over an arbitrary field. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical Pointwise

variable {V K : Type*} [Field K]

noncomputable def pointTranslate (z : V → K) : MvPolynomial V K →+* MvPolynomial V K :=
  eval₂Hom C fun i => X i + C (z i)

theorem point_translate_value (z : V → K) (P : MvPolynomial V K) :
    (pointTranslate z P).coeff 0 = eval z P := by
  have h : constantCoeff.comp (pointTranslate z) = eval z := by
    ext r <;> simp [pointTranslate]
  exact DFunLike.congr_fun h P

theorem point_ideal_order {z : V → K} {m : ℕ} {P : MvPolynomial V K}
    (h : P ∈ (RingHom.ker (eval z)) ^ m) :
    ∀ a ∈ (pointTranslate z P).support, m ≤ a.degree := by
  induction m generalizing P with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ m ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro F hF G hG a ha
      rw [map_mul] at ha
      obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
      have hc' : c.degree ≠ 0 := by
        intro hzero
        have he : c = 0 := by simpa only [Finsupp.degree_eq_zero_iff] using hzero
        subst c
        apply mem_support_iff.mp hc
        rw [point_translate_value]
        exact RingHom.mem_ker.mp hG
      rw [map_add]
      exact Nat.add_le_add (ih hF _ hb) (Nat.pos_of_ne_zero hc')
    · intro F G hF hG a ha
      rw [map_add] at ha
      exact (mem_union.mp (support_add ha)).elim (hF a) (hG a)

end FormalDerivative.Szpiro.FieldProfile.Line
