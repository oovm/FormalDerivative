import FormalDerivativeSchanuel.GraphJoinedRank

/-! A finite family recovering equally many independent algebraic readings
is independent. Apply this to the original exponential coordinates after
a rational change of the input directions. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent Complex Submodule
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem independent_of_full_recovery {ι : Type} [Finite ι] {x y : ι → ℂ}
    (hy : AlgebraicIndependent ℚ y) (hr : ∀ i, y i ∈ graphClosure (Set.range x)) :
    AlgebraicIndependent ℚ x := by
  let M := matroid ℚ ℂ
  have hi : M.Indep (Set.range y) := matroid_indep_iff.mpr hy.coe_range
  have h := hi.cardinalMk_le_cRk_of_subset (Set.range_subset_iff.mpr hr)
  obtain ⟨B,hB⟩ := M.exists_isBasis' (Set.range x)
  rw [Cardinal.mk_range_eq y hy.injective,graphClosure,Matroid.cRk_closure,
    ← hB.cardinalMk_eq_cRk] at h
  have hfin := Set.finite_range x
  have heq : B = Set.range x := hfin.eq_of_subset_of_encard_le' hB.subset
    ((Cardinal.toENat_le_iff_of_le_aleph0 hfin.lt_aleph0.le).mpr
      ((Cardinal.mk_range_le (f := x)).trans h))
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp (h.trans (Cardinal.mk_le_mk_of_subset hB.subset))
  have hinj := (Set.rangeFactorization_surjective (f := x)).bijective_of_nat_card_le
    (Nat.card_le_card_of_injective f f.injective)
  have hx : Function.Injective x := fun _ _ e => hinj.1 (Subtype.ext e)
  rw [← algebraicIndependent_subtype_range hx,← heq]
  exact matroid_indep_iff.mp hB.indep

theorem independent_exp_of_span {ι : Type} [Finite ι] {x y : ι → ℂ}
    (hy : AlgebraicIndependent ℚ (exp ∘ y))
    (hr : ∀ i, y i ∈ span ℚ (Set.range x)) :
    AlgebraicIndependent ℚ (exp ∘ x) := by
  apply independent_of_full_recovery hy
  rw [Set.range_comp]
  exact fun i => exp_mem_of_span (hr i)

theorem rational_shear_exp {ι : Type} [Finite ι] {a : ι → ℂ} {z b : ℂ}
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hi : LinearIndependent ℚ a)
    (hb : IsAlgebraic ℚ b) (hn : b ∉ span ℚ (Set.range a ∪ conj '' Set.range a))
    (hp : b = z + conj z ∨ b = z - conj z) (r : ι → ℚ) :
    let x : Option ι → ℂ := fun i => i.elim z (fun j => a j + r j • z)
    AlgebraicIndependent ℚ (exp ∘ x) := by
  let x : Option ι → ℂ := fun i => i.elim z (fun j => a j + r j • z)
  let y : Option ι → ℂ := fun i => i.elim z a
  have hy : AlgebraicIndependent ℚ (exp ∘ y) := by
    convert projection_exp_independent ha hi hb hn hp using 1
    funext i
    cases i <;> rfl
  apply independent_exp_of_span hy
  let T := span ℚ (Set.range x)
  have hz : z ∈ T := subset_span ⟨none,rfl⟩
  rintro (_|i)
  · exact hz
  · have hu : a i + r i • z ∈ T := subset_span ⟨some i,rfl⟩
    change a i ∈ T
    simpa only [add_sub_cancel_right] using T.sub_mem hu (T.smul_mem (r i) hz)

end FormalDerivativeSchanuel.GraphHermitian
