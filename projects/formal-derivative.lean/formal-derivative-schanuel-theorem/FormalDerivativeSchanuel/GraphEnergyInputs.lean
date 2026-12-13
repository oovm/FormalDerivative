import FormalDerivativeSchanuel.GraphEnergyArc

/-! Check transversality by two real linear-independence tests, and
state the conclusion on the exact range of the original input tuple. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex
variable {n : ℕ}

theorem conjugates_independent {a : Fin n → ℂ}
    (hr : LinearIndependent ℚ (fun i => (a i).re))
    (hi : LinearIndependent ℚ (fun i => (a i).im)) :
    LinearIndependent ℚ (Sum.elim a (conj ∘ a)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h j
  rw [Fintype.sum_sum_type] at h
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp only [add_re,re_sum,smul_re,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    conj_re,zero_re] at h₁
  simp only [add_im,im_sum,smul_im,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    conj_im,smul_neg,Finset.sum_neg_distrib,zero_im] at h₂
  have hp := Fintype.linearIndependent_iff.mp hr
    (fun i => g (.inl i) + g (.inr i)) (by simpa only [add_smul,Finset.sum_add_distrib] using h₁)
  have hm := Fintype.linearIndependent_iff.mp hi
    (fun i => g (.inl i) - g (.inr i)) (by
      simp only [sub_smul,Finset.sum_sub_distrib]
      rw [sub_eq_add_neg]
      exact h₂)
  rcases j with i|i <;> linarith only [hp i,hm i]

theorem energyArc_schanuel (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    {a : Fin n → ℂ} (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hr : LinearIndependent ℚ (fun i => (a i).re))
    (hi : LinearIndependent ℚ (fun i => (a i).im))
    {t : ℝ} (hl : -1 < t) (hu : t < 0) :
    let u : Fin (n+1) → ℂ := Fin.cons (energyArc t) a
    LinearIndependent ℚ u ∧ (n : Cardinal) + 1 ≤ Algebra.trdeg K
      ↥(IntermediateField.adjoin K (Set.range u ∪ Set.range (exp ∘ u))) := by
  have hc := conjugates_independent (a := a) hr hi
  obtain ⟨hre,_,he⟩ := energyArc_spec hl hu
  have hz : energyArc t ≠ 0 := fun h => hu.ne (by rw [← hre,h,zero_re])
  have H := algebraic_energy_schanuel K ha hc hz (by
    rw [he,ofReal_ofNat,show (2:ℂ) = 1 + 1 by norm_num]
    exact isAlgebraic_one.add isAlgebraic_one)
  refine ⟨energyArc_independent ha (hc.comp Sum.inl Sum.inl_injective) hl hu,?_⟩
  rw [Set.range_comp,Fin.range_cons,Set.image_insert_eq]
  rw [Set.range_comp] at H
  have hsets : insert (energyArc t) (Set.range a) ∪ insert (exp (energyArc t)) (exp '' Set.range a) =
      Set.range a ∪ exp '' Set.range a ∪ {energyArc t,exp (energyArc t)} := by
    ext u
    simp only [Set.mem_insert_iff,Set.mem_union,Set.mem_singleton_iff]
    tauto
  rw [hsets]
  exact H

end FormalDerivativeSchanuel.GraphHermitian
