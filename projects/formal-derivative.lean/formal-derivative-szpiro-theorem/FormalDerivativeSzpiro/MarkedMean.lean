import FormalDerivativeSzpiro.MarkedRotation

/-! The unnormalized sum over all places, with the same absolute values
and multiplicities as the marked projective height. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]
variable [NumberField K]

noncomputable def placeSum (f : AbsoluteValue K ℝ → ℝ) : ℝ :=
  (∑ v : InfinitePlace K, (v.mult : ℝ) * f v.val) +
    ∑ᶠ P : Place K, f (FinitePlace.mk P).val

def finiteTerms (f : AbsoluteValue K ℝ → ℝ) : Prop :=
  Function.HasFiniteSupport (fun P : Place K => f (FinitePlace.mk P).val)

theorem sum_add {f g : AbsoluteValue K ℝ → ℝ} (hf : finiteTerms f) (hg : finiteTerms g) :
    placeSum (fun v => f v + g v) = placeSum f + placeSum g := by
  unfold placeSum
  simp only [mul_add,Finset.sum_add_distrib]
  rw [finsum_add_distrib hf hg]
  ring

theorem sum_sub {f g : AbsoluteValue K ℝ → ℝ} (hf : finiteTerms f) (hg : finiteTerms g) :
    placeSum (fun v => f v - g v) = placeSum f - placeSum g := by
  unfold placeSum
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [finsum_sub_distrib hf hg]
  ring

theorem principal_terms {x : K} (hx : x ≠ 0) :
    finiteTerms (fun v => Real.log (v x)) := by
  refine (finite_nonunit hx).subset ?_
  intro P hp h
  apply hp
  change Real.log (FinitePlace.mk P x) = 0
  rw [finite_log_eq P hx,ord,h]
  simp

theorem sum_principal {x : K} (hx : x ≠ 0) :
    placeSum (fun v => Real.log (v x)) = 0 := by
  have hh : logHeight (fun _ : Fin 3 => x) = 0 := by
    have hc : (fun _ : Fin 3 => x) = x • (1 : Fin 3 → K) := by
      ext i
      simp
    rw [hc,logHeight_smul_eq_logHeight _ hx,logHeight_one]
  rw [height_places (a := fun _ : Fin 3 => x) hx] at hh
  simp only [ciSup_const] at hh
  exact hh

theorem positive_terms {x : K} (hx : x ≠ 0) :
    finiteTerms (fun v => Real.posLog (v x)) := by
  refine (finite_nonunit hx).subset ?_
  intro P hp h
  apply hp
  change Real.posLog (FinitePlace.mk P x) = 0
  rw [Real.posLog,finite_log_eq P hx,ord,h]
  simp

theorem sum_positive (x : K) :
    placeSum (fun v => Real.posLog (v x)) = logHeight₁ x := by
  rw [NumberField.logHeight₁_eq,placeSum]
  apply congrArg (fun y : ℝ => (∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x)) + y)
  let e := (FinitePlace.equivHeightOneSpectrum (K := K)).symm
  exact finsum_eq_of_bijective e e.bijective fun _ => rfl

noncomputable def peak (t : K) (v : AbsoluteValue K ℝ) : ℝ :=
  Real.log (⨆ i, v (affine t i))

theorem peak_terms {t : K} (ht : t ≠ 0) : finiteTerms (peak t) := by
  refine (finite_nonunit ht).subset ?_
  intro P hp h
  apply hp
  change Real.log (⨆ i, FinitePlace.mk P (affine t i)) = 0
  rw [finite_sup,← Real.posLog_eq_log_max_one
    (show 0 ≤ FinitePlace.mk P t from (FinitePlace.mk P).val.nonneg _),
    Real.posLog,finite_log_eq P ht,ord,h]
  simp

theorem sum_peak {t : K} (ht : t ≠ 0) :
    placeSum (peak t) = logHeight (affine t) :=
  (height_places (a := affine t) ht).symm

end FormalDerivative.Szpiro.FieldProfile.Line
