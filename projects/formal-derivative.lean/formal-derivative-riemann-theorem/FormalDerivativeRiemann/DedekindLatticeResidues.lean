import FormalDerivativeRiemann.DedekindScaleDifference

/-!
# 数域理想格上的整倍分解与高阶差分
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding
open scoped nonZeroDivisors Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

section Coordinates
variable {A ι : Type*} [AddCommGroup A] (b : A ≃+ (ι → ℤ)) (m : ℕ) [NeZero m]

noncomputable def residueRep (r : ι → Fin m) : A :=
  b.symm (fun i => ((r i).val : ℤ))

noncomputable def residueSplit : (ι → Fin m) × A ≃ A :=
  (Equiv.prodComm _ _).trans <|
    (Equiv.prodCongr b.toEquiv (Equiv.refl _)).trans <|
    (Equiv.arrowProdEquivProdArrow ι (fun _ => ℤ) (fun _ => Fin m)).symm.trans <|
    (Equiv.piCongrRight (fun _ => (Int.divModEquiv m).symm)).trans b.symm.toEquiv

theorem residueSplit_apply (r : ι → Fin m) (x : A) :
    residueSplit b m (r,x) = residueRep b m r + m • x := by
  apply b.injective
  rw [map_add, map_nsmul, residueRep, AddEquiv.apply_symm_apply]
  change b (b.symm (fun i => b x i * (m : ℤ) + ((r i).val : ℤ))) = _
  rw [AddEquiv.apply_symm_apply]
  funext i
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  ring

include b in
theorem coordinate_nsmul_injective : Function.Injective (fun x : A => m • x) := by
  intro x y he
  change m • x = m • y at he
  have h : residueSplit b m (0,x) = residueSplit b m (0,y) := by
    rw [residueSplit_apply, residueSplit_apply, he]
  exact congrArg Prod.snd ((residueSplit b m).injective h)

end Coordinates

variable (K : Type*) [Field K] [NumberField K] (J : (Ideal (𝓞 K))⁰)

abbrev ArchLattice := ↥(idealLattice K (FractionalIdeal.mk0 K J))

noncomputable def latticeCoords :
    ArchLattice K J ≃+ (Fin (Module.finrank ℤ (ArchLattice K J)) → ℤ) :=
  (Module.finBasis ℤ (ArchLattice K J)).equivFun.toAddEquiv

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 160000 in
private theorem mixed_lattice_rank (L : Submodule ℤ (mixedSpace K))
    [DiscreteTopology L] [IsZLattice (E := mixedSpace K) ℝ L] :
    Module.finrank ℤ L = Module.finrank ℚ K := by
  have hr := ZLattice.rank (E := mixedSpace K) ℝ L
  exact hr.trans (mixedEmbedding.finrank K)

set_option maxHeartbeats 160000 in
theorem archLattice_rank :
    Module.finrank ℤ (ArchLattice K J) = Module.finrank ℚ K := by
  unfold ArchLattice
  exact mixed_lattice_rank K (idealLattice K (FractionalIdeal.mk0 K J))

noncomputable def latticeDiff (m : ℕ) : (ArchLattice K J → ℂ) → ArchLattice K J → ℂ :=
  residueDiff (residueRep (latticeCoords K J) m)

theorem lattice_scaleDefect (m : ℕ) [NeZero m] {f : ArchLattice K J → ℂ} (hf : Summable f)
    (k : ℕ) :
    Summable ((latticeDiff K J m)^[k] f) ∧
    scaleDefect (m ^ Module.finrank ℚ K) m ((latticeDiff K J m)^[k] f) =
      ((m ^ Module.finrank ℚ K : ℕ) : ℂ)^k * scaleDefect (m ^ Module.finrank ℚ K) m f := by
  have h := scaleDefect_iterate (residueSplit (latticeCoords K J) m)
    (residueSplit_apply (latticeCoords K J) m)
    (coordinate_nsmul_injective (b := latticeCoords K J) m) hf k
  simpa only [Fintype.card_fun, Fintype.card_fin, archLattice_rank, latticeDiff] using h

end FormalDerivativeRiemann.Dedekind
