import FormalDerivativeSchanuel.GraphTripleEscape

/-! Three actual complex inputs, one algebraic total. Separation is
tested on the algebraic traces, not on their unknown exponential values. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent Complex Submodule
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem triple_input_escape {B : Set ℂ} {z : Fin 3 → ℂ}
    (ht : ∀ i, IsAlgebraic ℚ (z i + conj (z i)))
    (he : IsAlgebraic ℚ (∑ i, (z i * conj (z i) + exp (z i) * conj (exp (z i)))))
    (h₃ : exp (z 2) * conj (exp (z 2)) ∉ graphClosure
      (insert (exp (z 1) * conj (exp (z 1))) (insert (exp (z 0) * conj (exp (z 0))) B))) :
    ∃ i, z i ∉ graphClosure B := by
  let t := fun i => exp (z i) * conj (exp (z i))
  by_contra! hz
  obtain ⟨D,hd,hk⟩ := exists_graph_partial h₃
  have hkill : ∀ b ∈ B, D b = 0 := fun b hb => hk b (.inr (.inr hb))
  have hz' (i) : D (z i) = 0 := kills_graphClosure D hkill (hz i)
  have hc (i) : D (conj (z i)) = 0 := by
    have h := kills_graphClosure D hkill (algebraic_mem_graphClosure (ht i) B)
    simpa only [map_add,hz',zero_add] using h
  have h0 : D (t 0) = 0 := hk _ (.inr (.inl rfl))
  have h1 : D (t 1) = 0 := hk _ (.inl rfl)
  have h2 : D (t 2) = 1 := hd
  have h := kills_graphClosure D hkill (algebraic_mem_graphClosure he B)
  change D (∑ i, (z i * conj (z i) + t i)) = 0 at h
  rw [map_sum] at h
  simp only [map_add,Derivation.leibniz,hc,hz',smul_zero,zero_add] at h
  rw [Fin.sum_univ_three,h0,h1,h2,zero_add,zero_add] at h
  exact one_ne_zero h

theorem triple_energy_schanuel (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    {n : ℕ} {a : Fin n → ℂ} {z : Fin 3 → ℂ}
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hi : LinearIndependent ℚ a)
    (ht : ∀ i, IsAlgebraic ℚ (z i + conj (z i)))
    (he : IsAlgebraic ℚ ((∑ i, (normSq (z i) + normSq (exp (z i))) : ℝ) : ℂ))
    (hsep : let A := Set.range a ∪ conj '' Set.range a
            let b := fun i => z i + conj (z i)
            b 0 ∉ span ℚ A ∧ b 1 ∉ span ℚ (insert (b 0) A) ∧
              b 2 ∉ span ℚ (insert (b 1) (insert (b 0) A))) :
    let u := Sum.elim a z
    (n : Cardinal) + 3 ≤ Algebra.trdeg K
      ↥(IntermediateField.adjoin K (Set.range u ∪ Set.range (exp ∘ u))) := by
  let A := Set.range a ∪ conj '' Set.range a
  let B := exp '' A
  let b := fun i => z i + conj (z i)
  let t := fun i => exp (z i) * conj (exp (z i))
  have hA : ∀ v ∈ A, IsAlgebraic ℚ v := by
    rintro _ (⟨i,rfl⟩|⟨_,⟨i,rfl⟩,rfl⟩)
    · exact ha i
    · exact (ha i).algHom (conjAe.restrictScalars ℚ).toAlgHom
  have insertAlg {S : Set ℂ} (h : ∀ v ∈ S, IsAlgebraic ℚ v) (i) :
      ∀ v ∈ insert (b i) S, IsAlgebraic ℚ v := by
    rintro v (rfl|hv)
    · exact ht i
    · exact h v hv
  have ht' (i) : exp (b i) = t i := by simp [t,b,exp_add,exp_conj]
  have addImage (v : ℂ) (S : Set ℂ) : exp '' insert v S = insert (exp v) (exp '' S) := by
    ext w
    constructor
    · rintro ⟨u,rfl|hu,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨u,hu,rfl⟩
    · rintro (rfl|⟨u,hu,rfl⟩)
      · exact ⟨v,.inl rfl,rfl⟩
      · exact ⟨u,.inr hu,rfl⟩
  have h₁ : t 0 ∉ graphClosure B := by
    rw [← ht']
    exact fun h => hsep.1 ((exp_mem_iff_span hA (ht 0)).mp h)
  have h₂ : t 1 ∉ graphClosure (insert (t 0) B) := by
    have h := mt (exp_mem_iff_span (insertAlg hA 0) (ht 1)).mp hsep.2.1
    simpa only [addImage,exp_add,exp_conj,t,B,b] using h
  have h₃ : t 2 ∉ graphClosure (insert (t 1) (insert (t 0) B)) := by
    have h := mt (exp_mem_iff_span (insertAlg (insertAlg hA 0) 1) (ht 2)).mp hsep.2.2
    simpa only [addImage,exp_add,exp_conj,t,B,b] using h
  have hc : ∀ v ∈ B, conj v ∈ graphClosure B := by
    have hB : B ⊆ graphClosure B := (matroid ℚ ℂ).subset_closure _
    rintro _ ⟨v,hv,rfl⟩
    rw [← exp_conj]
    apply hB
    refine ⟨conj v,?_,rfl⟩
    rcases hv with h|⟨w,hw,rfl⟩
    · exact .inr ⟨_,h,rfl⟩
    · rw [conj_conj]
      exact .inl hw
  have he' : IsAlgebraic ℚ (∑ i, (z i * conj (z i) + exp (z i) * conj (exp (z i)))) := by
    simpa only [mul_conj,ofReal_sum,ofReal_add] using he
  obtain ⟨i,hu⟩ := triple_input_escape ht he' h₃
  let x := Sum.elim z (exp ∘ z)
  have hex : IsAlgebraic ℚ (∑ j, x j * conj (x j)) := by
    rw [Fintype.sum_sum_type]
    simpa only [x,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,Finset.sum_add_distrib] using he'
  obtain ⟨j,k,hj,hk⟩ := triple_escape hc hex (z i)
    (projection_conj_mem (Set.mem_insert _ _) (ht i) (.inl rfl))
    (.inr 0) (.inr 1) (.inr 2) h₁ h₂ h₃
  let u := Sum.elim a z
  have hx : ∀ j, x j ∈ Set.range u ∪ Set.range (exp ∘ u) := by
    rintro (l|l)
    · exact .inl ⟨.inr l,rfl⟩
    · exact .inr ⟨.inr l,rfl⟩
  refine rank_of_three_escapes K (exp_independent ha hi) ?_ hu hj hk ?_
    (.inl ⟨.inr i,rfl⟩) (hx j) (hx k)
  · rintro _ ⟨l,rfl⟩
    exact ⟨a l,.inl (Set.mem_range_self l),rfl⟩
  · rintro _ ⟨l,rfl⟩
    exact .inr ⟨.inl l,rfl⟩

end FormalDerivativeSchanuel.GraphHermitian
