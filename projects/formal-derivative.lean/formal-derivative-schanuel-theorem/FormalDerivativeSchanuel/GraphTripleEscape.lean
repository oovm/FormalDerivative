import FormalDerivativeSchanuel.GraphTripleCapacity

/-! Extract three independent coordinates in the original family.
Only the first one must have its conjugate available over the base. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι : Type} [Fintype ι] {B : Set ℂ} {x : ι → ℂ}

theorem folded_readings {u : ℂ} (hc : ∀ b ∈ B, conj b ∈ graphClosure B)
    (hu : conj u ∈ graphClosure (insert u B)) (j : ι)
    (hx : ∀ i, x i ∈ graphClosure (insert (x j) (insert u B)))
    (he : IsAlgebraic ℚ (∑ i, x i * conj (x i))) (i : ι) :
    x i * conj (x i) ∈ graphClosure (insert (x j) (insert u B)) := by
  let T := insert u B
  let S := insert (x j) T
  have hS : S ⊆ graphClosure S := (matroid ℚ ℂ).subset_closure _
  have ht : T ⊆ graphClosure S := (Set.subset_insert _ _).trans hS
  have hb : B ⊆ graphClosure S := (Set.subset_insert _ _).trans ht
  have hc' : ∀ b ∈ T, conj b ∈ graphClosure S := by
    rintro b (rfl|h)
    · exact graphClosure_trans ht hu
    · exact graphClosure_trans hb (hc b h)
  have hj : conj (x j) ∈ graphClosure S := by
    have hf := energy_fold (B := T) j hx (algebraic_mem_graphClosure he _)
      (algebraic_mem_graphClosure (isAlgebraic_zero (R := ℚ) (A := ℂ)) _) (by simp)
    refine graphClosure_trans ?_ hf
    rintro b (rfl|h|⟨v,hv,rfl⟩)
    · exact hS (Set.mem_insert _ _)
    · exact ht h
    · exact hc' v hv
  have hbar : conj (x i) ∈ graphClosure S := by
    refine conj_graphClosure ?_ (hx i)
    rintro b (rfl|h)
    · exact hj
    · exact hc' b h
  exact mem_graphClosure.mpr ((mem_graphClosure.mp (hx i)).mul (mem_graphClosure.mp hbar))

theorem triple_escape (hc : ∀ b ∈ B, conj b ∈ graphClosure B)
    (he : IsAlgebraic ℚ (∑ i, x i * conj (x i)))
    (u : ℂ) (hu : conj u ∈ graphClosure (insert u B))
    (p q r : ι)
    (h₁ : x p * conj (x p) ∉ graphClosure B)
    (h₂ : x q * conj (x q) ∉ graphClosure (insert (x p * conj (x p)) B))
    (h₃ : x r * conj (x r) ∉ graphClosure
      (insert (x q * conj (x q)) (insert (x p * conj (x p)) B))) :
    ∃ j k, x j ∉ graphClosure (insert u B) ∧
      x k ∉ graphClosure (insert (x j) (insert u B)) := by
  have h (j : ι) : ∃ k, x k ∉ graphClosure (insert (x j) (insert u B)) := by
    by_contra! hall
    have hf := folded_readings hc hu j hall he
    exact triple_capacity h₁ h₂ h₃ (hf p) (hf q) (hf r)
  obtain ⟨j,hj⟩ := h p
  obtain ⟨k,hk⟩ := h j
  exact ⟨j,k,fun hm => hj ((matroid ℚ ℂ).closure_subset_closure
    (Set.subset_insert _ _) hm),hk⟩

theorem rank_of_three_escapes (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    {n : ℕ} {a : Fin n → ℂ} {u v w : ℂ} {S : Set ℂ}
    (hi : AlgebraicIndependent ℚ a) (ha : Set.range a ⊆ B)
    (hu : u ∉ graphClosure B) (hv : v ∉ graphClosure (insert u B))
    (hw : w ∉ graphClosure (insert v (insert u B)))
    (hs : Set.range a ⊆ S) (hus : u ∈ S) (hvs : v ∈ S) (hws : w ∈ S) :
    (n : Cardinal) + 3 ≤ Algebra.trdeg K ↥(IntermediateField.adjoin K S) := by
  let b : Option (Fin n) → ℂ := fun i => i.elim u a
  let c : Option (Option (Fin n)) → ℂ := fun i => i.elim v b
  let d : Option (Option (Option (Fin n))) → ℂ := fun i => i.elim w c
  have hb : AlgebraicIndependent ℚ b :=
    option_iff.mpr ⟨hi,fun h => hu ((matroid ℚ ℂ).closure_subset_closure ha
      (mem_graphClosure.mpr h))⟩
  have hbr : Set.range b ⊆ insert u B := by
    rintro _ ⟨_|i,rfl⟩
    · exact Set.mem_insert _ _
    · exact .inr (ha (Set.mem_range_self i))
  have hc : AlgebraicIndependent ℚ c :=
    option_iff.mpr ⟨hb,fun h => hv ((matroid ℚ ℂ).closure_subset_closure hbr
      (mem_graphClosure.mpr h))⟩
  have hcr : Set.range c ⊆ insert v (insert u B) := by
    rintro _ ⟨_|i,rfl⟩
    · exact Set.mem_insert _ _
    · exact .inr (hbr (Set.mem_range_self i))
  have hd : AlgebraicIndependent ℚ d :=
    option_iff.mpr ⟨hc,fun h => hw ((matroid ℚ ℂ).closure_subset_closure hcr
      (mem_graphClosure.mpr h))⟩
  have hds : ∀ i, d i ∈ S := by
    rintro (_|(_|(_|i)))
    · exact hws
    · exact hvs
    · exact hus
    · exact hs (Set.mem_range_self i)
  have h := rank_of_graph_readings K hd hds
  rw [Cardinal.mk_option,Cardinal.mk_option,Cardinal.mk_option,Cardinal.mk_fin] at h
  convert h using 1
  ring

end FormalDerivativeSchanuel.GraphHermitian
