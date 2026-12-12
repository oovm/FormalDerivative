import FormalDerivativeSchanuel.FieldTrdeg

/-!
# Recovering a transcendence bound from specified graph coordinates

The arithmetic rank hypothesis is explicit. No modular-value theorem
or algebraic independence of the output graph is assumed implicitly.
-/

namespace FormalDerivativeSchanuel.GraphRecovery

open Cardinal AlgebraicIndependent

universe u
variable {K C : Type u} [Field K] [Field C] [Algebra K C]

/-- An independent subset of the recovered values lifts into the coordinate field. -/
theorem rank_le_trdeg_of_mem {S : Set C} {L : IntermediateField K C}
    (h : ∀ a ∈ S, a ∈ L) :
    (matroid K C).cRk S ≤ Algebra.trdeg K L := by
  obtain ⟨I, hI⟩ := (matroid K C).exists_isBasis S (by simp)
  rw [← hI.cardinalMk_eq_cRk]
  let v : I → L := fun a => ⟨a.val, h a (hI.subset a.property)⟩
  have hi : AlgebraicIndependent K v :=
    AlgebraicIndependent.of_comp L.val (matroid_indep_iff.mp hI.indep)
  exact hi.cardinalMk_le_trdeg

/-- A single missing coordinate costs at most one dimension. -/
theorem recover_except_one {S : Set C} {L : IntermediateField K C}
    {n : ℕ} {r : C}
    (h : ∀ a ∈ S, a ∈ L)
    (hr : (n : Cardinal) + 1 ≤ (matroid K C).cRk (insert r S)) :
    (n : Cardinal) ≤ Algebra.trdeg K L := by
  let M := matroid K C
  have hunion := M.cRk_inter_add_cRk_union_le S {r}
  have h1 : M.cRk {r} ≤ 1 := (M.cRk_le_cardinalMk _).trans_eq (mk_singleton r)
  have hbound : (n : Cardinal) + 1 ≤ Algebra.trdeg K L + 1 := by
    rw [Set.insert_eq, Set.union_comm] at hr
    exact hr.trans ((le_add_self.trans hunion).trans (add_le_add (rank_le_trdeg_of_mem h) h1))
  by_contra! hlt
  have hf : Algebra.trdeg K L < ℵ₀ := hlt.trans natCast_lt_aleph0
  have hs : Order.succ (Algebra.trdeg K L) ≤ (n : Cardinal) := Order.succ_le_of_lt hlt
  rw [← Cardinal.cast_toNat_of_lt_aleph0 hf, Cardinal.succ_natCast,
    Cardinal.cast_toNat_of_lt_aleph0 hf] at hs
  rw [← Cardinal.succ_natCast] at hbound
  exact (not_lt_of_ge (hbound.trans hs)) (Order.lt_succ _)

/-- For x = log q, y = p x, and t exp(y) = c, recover q, p, t
from the four specified graph coordinates. The fourth witness r may be absent. -/
theorem two_le_trdeg_of_slope {x y q p t r : C} {c : K} (E : C → C)
    (hx : x ≠ 0) (hey : E y ≠ 0) (hq : E x = q)
    (hy : y = p * x) (ht : t * E y = algebraMap K C c)
    (hr : (2 : Cardinal) + 1 ≤ (matroid K C).cRk (insert r {q, p, t})) :
    (2 : Cardinal) ≤ Algebra.trdeg K
      ↥(IntermediateField.adjoin K ({x, y, E x, E y} : Set C)) := by
  let L := IntermediateField.adjoin K ({x, y, E x, E y} : Set C)
  have hmem : ∀ a ∈ ({q, p, t} : Set C), a ∈ L := by
    have hX : x ∈ L := IntermediateField.subset_adjoin K _ (by simp)
    have hY : y ∈ L := IntermediateField.subset_adjoin K _ (by simp)
    have hE : E y ∈ L := IntermediateField.subset_adjoin K _ (by simp)
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · rw [← hq]
      exact IntermediateField.subset_adjoin K _ (by simp)
    · rw [(eq_div_iff hx).mpr hy.symm]
      exact L.div_mem hY hX
    · rw [(eq_div_iff hey).mpr ht]
      exact L.div_mem (L.algebraMap_mem c) hE
  simpa using recover_except_one (n := 2) hmem (by simpa using hr : ((2 : ℕ) : Cardinal) + 1 ≤
    (matroid K C).cRk (insert r {q, p, t}))

/-- If the slope is a scalar, a multiplicative dependence of the other
two recovered values would leave at most two independent witnesses. -/
theorem no_power_relation_of_scalar_slope {q p t r : C} {c a : K}
    {m n : ℕ} (hn : 0 < n) (hq : q ≠ 0) (hp : p = algebraMap K C a)
    (hr : (2 : Cardinal) + 1 ≤ (matroid K C).cRk (insert r {q, p, t})) :
    q ^ m * t ^ n ≠ algebraMap K C c := by
  intro h
  let A := Algebra.adjoin K ({q, r} : Set C)
  have hqA : IsAlgebraic A q :=
    isAlgebraic_algebraMap (⟨q, Algebra.subset_adjoin (by simp)⟩ : A)
  have hcA (b : K) : IsAlgebraic A (algebraMap K C b) :=
    isAlgebraic_algebraMap (⟨_, A.algebraMap_mem b⟩ : A)
  have htA : IsAlgebraic A t := by
    apply IsAlgebraic.of_pow hn
    refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m hq))
      (hqA.pow m) ?_
    rw [h]
    exact hcA c
  let M := matroid K C
  have hsub : insert r ({q, p, t} : Set C) ⊆ M.closure {q, r} := by
    rw [show M = matroid K C from rfl, matroid_closure_eq]
    intro z hz
    change z ∈ Subalgebra.algebraicClosure A C
    rw [Subalgebra.mem_algebraicClosure]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact isAlgebraic_algebraMap (⟨z, Algebra.subset_adjoin (by simp)⟩ : A)
    · exact hqA
    · rw [hp]
      exact hcA a
    · exact htA
  have hle : M.cRk (insert r {q, p, t}) ≤ 2 := by
    refine (M.cRk_mono hsub).trans ?_
    rw [M.cRk_closure]
    exact (M.cRk_le_cardinalMk _).trans
      (mk_insert_le.trans (by rw [mk_singleton, one_add_one_eq_two]))
  have hlt := Order.lt_succ ((2 : ℕ) : Cardinal.{u})
  rw [Cardinal.succ_natCast] at hlt
  exact (not_lt_of_ge (hr.trans hle)) (by simpa using hlt)

/-- If the last witness is a scalar, two slopes and one value recover
the whole rank bound, without an independence assumption on the graph. -/
theorem three_le_trdeg_of_slopes {x y z q p t : C} {b : K} (E : C → C)
    (hx : x ≠ 0) (hq : E x = q) (hy : y = p * x) (hz : z = t * x)
    (hr : (3 : Cardinal) ≤ (matroid K C).cRk (insert (algebraMap K C b) {q, p, t})) :
    (3 : Cardinal) ≤ Algebra.trdeg K
      ↥(IntermediateField.adjoin K ({x, y, z, E x, E y, E z} : Set C)) := by
  let L := IntermediateField.adjoin K ({x, y, z, E x, E y, E z} : Set C)
  refine hr.trans (rank_le_trdeg_of_mem (L := L) ?_)
  have hX : x ∈ L := IntermediateField.subset_adjoin K _ (by simp)
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact L.algebraMap_mem b
  · rw [← hq]
    exact IntermediateField.subset_adjoin K _ (by simp)
  · rw [(eq_div_iff hx).mpr hy.symm]
    exact L.div_mem (IntermediateField.subset_adjoin K _ (by simp)) hX
  · rw [(eq_div_iff hx).mpr hz.symm]
    exact L.div_mem (IntermediateField.subset_adjoin K _ (by simp)) hX

end FormalDerivativeSchanuel.GraphRecovery
