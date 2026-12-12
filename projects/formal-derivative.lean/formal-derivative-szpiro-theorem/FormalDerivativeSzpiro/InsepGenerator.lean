import FormalDerivativeSzpiro.InsepKernel

/-! The separating parameter generates the field over the Frobenius image. -/
namespace FormalDerivative.Szpiro.Insep
open WeierstrassCurve
open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

open IntermediateField

variable (F K : Type*) [Field F] [Field K] [Algebra F⟮X⟯ K]
  [Algebra.IsSeparable F⟮X⟯ K] [Algebra F K] [IsScalarTower F F⟮X⟯ K]
  (p : ℕ) [Fact p.Prime] [CharP F p] [CharP K p] [PerfectRing F p]

theorem power_generator :
    IntermediateField.adjoin (frobenius K p).fieldRange
      {algebraMap F⟮X⟯ K RatFunc.X} = ⊤ := by
  let L := (frobenius K p).fieldRange
  let U := IntermediateField.adjoin L {algebraMap F⟮X⟯ K RatFunc.X}
  have hp (z : K) : z^p ∈ U :=
    U.algebraMap_mem (⟨z^p,RingHom.mem_fieldRange.mpr ⟨z,rfl⟩⟩ : L)
  have hbase (z : F⟮X⟯) : algebraMap F⟮X⟯ K z ∈ U := by
    have hz : z ∈ IntermediateField.adjoin F {(RatFunc.X : F⟮X⟯)} := by
      rw [RatFunc.adjoin_X]
      exact IntermediateField.mem_top
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact mem_adjoin_simple_self L _
    | algebraMap c =>
      obtain ⟨b,hb⟩ := surjective_frobenius F p c
      rw [← IsScalarTower.algebraMap_apply F F⟮X⟯ K,← hb,frobenius_def,map_pow]
      exact hp _
    | add a b _ _ ha hb => rw [map_add]; exact U.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact U.mul_mem ha hb
    | inv a _ ha => rw [map_inv₀]; exact U.inv_mem ha
  refine top_unique fun z _ => ?_
  have hz : z ∈ IntermediateField.adjoin F⟮X⟯ {z^p} := by
    rw [← adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F⟮X⟯ K
      (Algebra.IsSeparable.isSeparable F⟮X⟯ z) p]
    exact mem_adjoin_simple_self _ _
  change z ∈ U
  suffices h : ∀ w ∈ IntermediateField.adjoin F⟮X⟯ {z^p}, w ∈ U from h z hz
  intro w hw
  induction hw using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hp z
  | algebraMap c => exact hbase c
  | add a b _ _ ha hb => exact U.add_mem ha hb
  | mul a b _ _ ha hb => exact U.mul_mem ha hb
  | inv a _ ha => exact U.inv_mem ha

variable [Algebra F[X] K] [IsScalarTower F[X] F⟮X⟯ K]

theorem function_kernel (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (y : K) : D y = 0 ↔ ∃ z : K, z^p = y := by
  have hx : D (algebraMap F⟮X⟯ K RatFunc.X) ≠ 0 := by
    rw [← RatFunc.algebraMap_X,← IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K,
      hDmap,derivative_X,map_one]
    exact one_ne_zero
  exact kernel_iff p D hD hx (power_generator F K p) y

end FormalDerivative.Szpiro.Insep
