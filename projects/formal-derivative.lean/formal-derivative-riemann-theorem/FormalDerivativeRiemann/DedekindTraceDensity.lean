import FormalDerivativeRiemann.DedekindTraceQuotient
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Products and conjugates stay in the trace partner. Thus the test space
provided by the trace pairing is already uniformly dense on the quotient. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

theorem traceCharacter_mul (y z : idealLattice K (tracePartner I)) :
    traceCharacter I y * traceCharacter I z = traceCharacter I (y + z) := by
  ext1 p
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
  rw [ContinuousMap.mul_apply, traceCharacter_mk, traceCharacter_mk, traceCharacter_mk,
    ← tracePhase_add, traceReadout_comm x (y + z).val, Submodule.coe_add, map_add,
    traceReadout_comm y.val x, traceReadout_comm z.val x]

theorem traceCharacter_star (y : idealLattice K (tracePartner I)) :
    star (traceCharacter I y) = traceCharacter I (-y) := by
  ext1 p
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
  rw [ContinuousMap.star_apply, traceCharacter_mk, traceCharacter_mk,
    traceReadout_comm x (-y).val, Submodule.coe_neg, map_neg, traceReadout_comm y.val x]
  change conj (tracePhase _) = _
  simp only [tracePhase, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul, neg_neg]

private theorem traceCharacter_unit : traceCharacter I 0 = 1 := by
  ext1 p
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
  rw [traceCharacter_mk, Submodule.coe_zero, traceReadout_comm, map_zero]
  simp [tracePhase]

private noncomputable def traceAlgebra : StarSubalgebra ℂ C(IdealTorus I, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range (traceCharacter I))
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range (traceCharacter I)) ≤
      star (Algebra.adjoin ℂ (Set.range (traceCharacter I)))
    apply Algebra.adjoin_le
    rintro _ ⟨y, rfl⟩
    exact Algebra.subset_adjoin ⟨-y, (traceCharacter_star I y).symm⟩

private theorem traceAlgebra_span :
    (traceAlgebra I).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range (traceCharacter I)) := by
  apply Algebra.adjoin_eq_span_of_subset
  intro f hf
  apply Submodule.subset_span
  induction hf using Submonoid.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨0, traceCharacter_unit I⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨y, rfl⟩ := ha
    obtain ⟨z, rfl⟩ := hb
    exact ⟨y + z, (traceCharacter_mul I y z).symm⟩

theorem traceCharacter_span_dense :
    (Submodule.span ℂ (Set.range (traceCharacter I))).topologicalClosure = ⊤ := by
  have : CompactSpace (IdealTorus I) := idealTorus_compact I
  have sep : (traceAlgebra I).SeparatesPoints := by
    intro p q hpq
    obtain ⟨y, hy⟩ := traceCharacter_separates I hpq
    have hm : traceCharacter I y ∈ traceAlgebra I := Algebra.subset_adjoin ⟨y, rfl⟩
    exact ⟨_, ⟨traceCharacter I y, hm, rfl⟩, hy⟩
  rw [← traceAlgebra_span]
  exact congrArg (fun A : StarSubalgebra ℂ C(IdealTorus I, ℂ) => A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ sep)

end FormalDerivativeRiemann.Dedekind
