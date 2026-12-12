import FormalDerivativeRiemann.DedekindLatticeResidues

/-!
# 整格上的锥级数与缩放因子
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


open Ideal NumberField.Units NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone
open scoped Classical

variable (J : (Ideal (𝓞 K))⁰)

noncomputable def latticeZetaTerm (s : ℂ) (x : ArchLattice K J) : ℂ :=
  if x.val ∈ fundamentalCone K then
    1 / (((mixedEmbedding.norm x.val / absNorm J.val : ℝ) : ℂ) ^ s)
  else 0

theorem latticeZetaTerm_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (latticeZetaTerm K J s) (coneSeries K J s) := by
  let e : idealSet K J → ArchLattice K J := fun a => ⟨a.val, a.property.2⟩
  have hi : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun x : ArchLattice K J => x.val) h)
  have hz (x : ArchLattice K J) (hx : x ∉ Set.range e) : latticeZetaTerm K J s x = 0 := by
    apply ite_eq_right
    exact fun h => hx ⟨⟨x.val, h, x.property⟩, rfl⟩
  apply (hi.hasSum_iff hz).mp
  have hc := classZeta_cone_hasSum (J := J) (C := (ClassGroup.mk0 J)⁻¹) (inv_inv _).symm hs
  refine hc.summable.hasSum.congr_fun fun a => ?_
  change latticeZetaTerm K J s (e a) = _
  rw [latticeZetaTerm, ite_eq_left (show (e a).val ∈ fundamentalCone K from a.property.1)]
  rfl

theorem latticeZetaTerm_scale (m : ℕ) [NeZero m] (s : ℂ) (x : ArchLattice K J) :
    latticeZetaTerm K J s (m • x) =
      (1 / (((m ^ Module.finrank ℚ K : ℕ) : ℂ) ^ s)) * latticeZetaTerm K J s x := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hv : (m • x : ArchLattice K J).val = (m:ℝ) • x.val := by
    rw [Nat.cast_smul_eq_nsmul]
    rfl
  simp only [latticeZetaTerm, hv, smul_mem_iff_mem hm]
  split
  · rw [mixedEmbedding.norm_smul, abs_of_nonneg (Nat.cast_nonneg _), mul_div_assoc, ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by positivity)
        (div_nonneg (mixedEmbedding.norm_nonneg _) (Nat.cast_nonneg _)),
      ← Nat.cast_pow, ofReal_natCast, div_mul_div_comm, one_mul]
  · rw [mul_zero]

noncomputable def dilationFactor (q : ℕ) (s : ℂ) : ℂ := 1 - q * (1 / (q : ℂ) ^ s)

theorem cone_scaleDefect (m : ℕ) [NeZero m] {s : ℂ} (hs : 1 < s.re) :
    scaleDefect (m ^ Module.finrank ℚ K) m (latticeZetaTerm K J s) =
      dilationFactor (m ^ Module.finrank ℚ K) s * coneSeries K J s := by
  unfold scaleDefect
  simp_rw [latticeZetaTerm_scale K J m s]
  rw [tsum_mul_left, (latticeZetaTerm_hasSum K J hs).tsum_eq, dilationFactor]
  ring

end FormalDerivativeRiemann.Dedekind
