import FormalDerivativeSzpiro.MarkedPointTable

/-! Each mixed coefficient is read by an integral test vector.
Mapping to a field before or after forming the vector gives the same test. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical

variable {A K V : Type*} [CommRing A] [Field K]

noncomputable def pointTest (z : V → A) (a b : V →₀ ℕ) : A :=
  (eval₂Hom C (fun i => X i + C (z i)) (monomial b 1)).coeff a

theorem point_test_map (f : A →+* K) (z : V → A) (a b : V →₀ ℕ) :
    f (pointTest z a b) = (pointTranslate (f ∘ z) (monomial b 1)).coeff a := by
  have he : (MvPolynomial.map f).comp (eval₂Hom C (fun i => X i + C (z i))) =
      (pointTranslate (f ∘ z)).comp (MvPolynomial.map f) := by
    ext r i <;> simp [pointTranslate]
  have h := DFunLike.congr_fun he (monomial b 1)
  simp only [RingHom.comp_apply,map_monomial,map_one] at h
  rw [pointTest,← coeff_map,h]

variable [Finite V] {d : ℕ}

theorem point_expand_cap (v : ↥(pointIndices V (d+1)) → K) :
    slotCap (fun _ => 1) d (pointExpand (d+1) v) := by
  apply slotCap.sum
  intro b _ a ha
  have he : a = b.val := mem_singleton.mp (support_monomial_subset ha)
  rw [he]
  simpa only [slotCost,one_mul,Finsupp.degree_apply] using
    Nat.le_of_lt_succ ((point_index_mem _).mp b.property)

theorem point_expand_read (f : A →+* K) (z : V → A) (a : V →₀ ℕ)
    (v : ↥(pointIndices V d) → K) :
    (pointTranslate (f ∘ z) (pointExpand d v)).coeff a =
      ∑ b, v b * f (pointTest z a b.val) := by
  rw [pointExpand,map_sum,coeff_sum]
  refine sum_congr rfl fun b _ => ?_
  have he : monomial b.val (v b) = C (v b) * monomial b.val 1 := by
    rw [C_mul_monomial,mul_one]
  rw [he,map_mul,point_test_map,pointTranslate,eval₂Hom_C,coeff_C_mul]

end FormalDerivative.Szpiro.FieldProfile.Line
