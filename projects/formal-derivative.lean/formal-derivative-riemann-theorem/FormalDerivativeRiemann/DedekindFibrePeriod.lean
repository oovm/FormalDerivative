import FormalDerivativeRiemann.DedekindUnitShift

/-! The unit action is a permutation even for a nonintegral representative.
Consequently the radial theta family descends to the unit torus. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
open NumberField.Units NumberField.Units.dirichletUnitTheorem

theorem idealLattice_unit_mem (u : (𝓞 K)ˣ) {y : mixedSpace K} (hy : y ∈ idealLattice K I) :
    u • y ∈ idealLattice K I := by
  obtain ⟨a, ha, rfl⟩ := (mem_idealLattice K I).mp hy
  rw [unitSMul_smul, ← map_mul]
  apply (mem_idealLattice K I).mpr
  refine ⟨u.val • a, (I : Submodule (𝓞 K) K).smul_mem u.val ha, ?_⟩
  rw [Algebra.smul_def]

private noncomputable def puncturedUnitMap (u : (𝓞 K)ˣ)
    (y : {y : idealLattice K I // y ≠ 0}) : {y : idealLattice K I // y ≠ 0} :=
  ⟨⟨u • y.val.val, idealLattice_unit_mem I u y.val.property⟩, by
    intro h
    exact y.property (Subtype.ext ((unit_smul_eq_zero u y.val.val).mp
      (congrArg Subtype.val h)))⟩

noncomputable def puncturedUnitPerm (u : (𝓞 K)ˣ) :
    Equiv.Perm {y : idealLattice K I // y ≠ 0} where
  toFun := puncturedUnitMap I u
  invFun := puncturedUnitMap I u⁻¹
  left_inv y := Subtype.ext (Subtype.ext (inv_smul_smul u y.val.val))
  right_inv y := Subtype.ext (Subtype.ext (smul_inv_smul u y.val.val))

theorem puncturedUnitPerm_apply (u : (𝓞 K)ˣ) (y : {y : idealLattice K I // y ≠ 0}) :
    (puncturedUnitPerm I u y).val.val = u • y.val.val := rfl

theorem fibreTheta_unit (t : ℝ) (x : logSpace K) (u : (𝓞 K)ˣ) :
    fibreTheta I t (logEmbedding K (Additive.ofMul u) + x) = fibreTheta I t x := by
  unfold fibreTheta puncturedTheta
  refine Eq.trans ?_ ((puncturedUnitPerm I u).tsum_eq
    (fun y => mixedGaussian (fibreScale I t x) y.val.val))
  apply tsum_congr
  intro y
  rw [puncturedUnitPerm_apply, fibreGaussian_unit]

theorem fibreTheta_period (t : ℝ) (x : logSpace K) (l : unitLattice K) :
    fibreTheta I t (l.val + x) = fibreTheta I t x := by
  obtain ⟨u, _, hu⟩ := l.property
  rw [← hu]
  exact fibreTheta_unit I t x u.toMul

end FormalDerivativeRiemann.Dedekind
