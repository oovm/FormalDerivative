import FormalDerivativeSzpiro.MarkedSelect

/-! Selected logarithmic Jacobians, with the genuine archimedean
multiplicities and the unnormalized logarithmic prime costs. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]
variable [NumberField K]

omit [NumberField K] in
private theorem sup_pos (v : AbsoluteValue K ℝ) {a : Fin 3 → K} (ha : a 0 ≠ 0) :
    0 < ⨆ i, v (a i) :=
  (v.pos ha).trans_le (le_ciSup (Finite.bddAbove_range (fun i : Fin 3 => v (a i))) 0)

theorem height_places {a : Fin 3 → K} (ha : a 0 ≠ 0) :
    logHeight a =
      (∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (⨆ i, v (a i))) +
      ∑ᶠ P : Place K, Real.log (⨆ i, FinitePlace.mk P (a i)) := by
  have hn : a ≠ 0 := fun h => ha (congrFun h 0)
  have hpos := (mulHeight_pos a).ne'
  rw [NumberField.mulHeight_eq hn,mul_ne_zero_iff] at hpos
  rw [logHeight_eq_log_mulHeight,NumberField.mulHeight_eq hn,
    Real.log_mul hpos.1 hpos.2,Real.log_prod,Real.log_finprod]
  · congr 1
    · simp only [Real.log_pow]
    · let e := (FinitePlace.equivHeightOneSpectrum (K := K)).symm
      symm
      exact finsum_eq_of_bijective e e.bijective fun _ => rfl
  · exact fun v => sup_pos v.val ha
  · exact fun v _ => pow_ne_zero _ (sup_pos v.val ha).ne'

noncomputable def arch (t : K) (r : InfinitePlace K → Fin 3) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v (jac t (r v)))

noncomputable def finiteLog (t : K) (s : Place K → Fin 3) : ℝ :=
  ∑ᶠ P : Place K, Real.log (FinitePlace.mk P (jac t (s P)))

noncomputable def score (t : K) (r : InfinitePlace K → Fin 3) (s : Place K → Fin 3) : ℝ :=
  arch t r + finiteLog t s - ∑ᶠ P, penalty t (s P) P

omit [NumberField K] in
theorem select_infinite (t : K) :
    ∃ r : InfinitePlace K → Fin 3,
      ∀ v : InfinitePlace K, (⨆ i, v (jac t i)) = v (jac t (r v)) := by
  have h (v : InfinitePlace K) : ∃ i, (⨆ j, v (jac t j)) = v (jac t i) := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
      (fun j => v (jac t j)) Finset.univ_nonempty
    exact ⟨i,ciSup_eq_of_forall_le_of_forall_lt_exists_gt
      (fun j => hi j (Finset.mem_univ _)) (fun _ hw => ⟨i,hw⟩)⟩
  exact Classical.axiomOfChoice h

theorem select_score {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    ∃ (r : InfinitePlace K → Fin 3) (s : Place K → Fin 3),
      score t r s = logHeight (jac t) - truncated (jac t) := by
  obtain ⟨r,hr⟩ := select_infinite t
  obtain ⟨s,hv,hp⟩ := select_finite ht hs
  have he (P : Place K) :
      (⨆ j, FinitePlace.mk P (jac t j)) = FinitePlace.mk P (jac t (s P)) := by
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ (fun _ hw => ⟨s P,hw⟩)
    intro j
    rw [FinitePlace.mk_apply,FinitePlace.mk_apply,FinitePlace.norm_embedding',
      FinitePlace.norm_embedding']
    exact (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal P)).monotone (hv P j)
  refine ⟨r,s,?_⟩
  rw [score,hp,height_places (regular ht hs 0).2]
  simp_rw [hr,he]
  rfl

end FormalDerivative.Szpiro.FieldProfile.Line
