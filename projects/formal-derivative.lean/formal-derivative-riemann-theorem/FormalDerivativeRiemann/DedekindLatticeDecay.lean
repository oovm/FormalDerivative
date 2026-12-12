import FormalDerivativeRiemann.DedekindNormalizedDifference

/-!
# 任意数域上的理想格差分在无穷远的一致幂次界
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Finset
open scoped nonZeroDivisors Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem scaled_power_bound {r C σ : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C) (d k : ℕ)
    {s : ℂ} (hs : σ ≤ s.re) :
    ‖1 / (((r^d : ℝ) : ℂ) ^ s)‖ * (C * (r⁻¹)^k) ≤ C * r ^ (-((d : ℝ)*σ + k)) := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hp d), one_div,
    ← Real.rpow_natCast_mul hp.le, inv_pow]
  calc
    _ = C * r ^ (-((d : ℝ) * s.re + k)) := by
      rw [Real.rpow_neg hp.le, Real.rpow_add hp, Real.rpow_natCast, mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr
      (neg_le_neg (add_le_add_left (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d)) _))) hC

variable {K : Type*} [Field K] [NumberField K] (W : LogWeight K) (J : (Ideal (𝓞 K))⁰)

theorem smooth_residue_decay {R : Type*} [Fintype R] (v : R → ArchLattice K J)
    (k : ℕ) {A : Set ℂ} (hA : IsCompact A) {σ : ℝ} (hσ : ∀ s ∈ A, σ ≤ s.re) :
    ∃ C B : ℝ, 0 ≤ C ∧ ∀ x : ArchLattice K J, B ≤ ‖x‖ → ∀ s ∈ A,
      ‖(residueDiff v)^[k] (smoothZetaTerm W J s) x‖ ≤
        C * ‖x‖ ^ (-((Module.finrank ℚ K : ℝ) * σ + k)) := by
  let V (r : R) := (v r).val
  let F (p : mixedEmbedding.mixedSpace K × ℂ) := archZetaKernel W J p.2 p.1
  obtain ⟨C,hC,h⟩ := normalized_difference_bound (F := F)
    (fun p hp => archZetaKernel_joint_smooth W J p.2 hp) k hA V
  let L := ∑ r, ‖V r‖
  refine ⟨C, max 1 (2 * k * L), hC, ?_⟩
  intro x hx s hs
  obtain ⟨h1, h2⟩ := max_le_iff.mp hx
  have hp : 0 < ‖x‖ := zero_lt_one.trans_le h1
  have hsmall : (k : ℝ) * (‖x‖⁻¹ * L) ≤ 1/2 := by
    rw [← mul_assoc, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  let g (y : ArchLattice K J) := (‖x‖⁻¹ • y.val, s)
  have hg (r : R) (y : ArchLattice K J) :
      g (v r + y) = scaledShift V ‖x‖⁻¹ r + g y := by
    simp only [g, scaledShift, V, Submodule.coe_add, smul_add, Prod.mk_add_mk, zero_add]
  let a : ℂ := 1 / (((‖x‖ ^ Module.finrank ℚ K : ℝ) : ℂ) ^ s)
  have ha (y : ArchLattice K J) : smoothZetaTerm W J s y = a * F (g y) := by
    have he := archZetaKernel_smul W J hp.ne' s (‖x‖⁻¹ • y.val)
    rw [smul_inv_smul₀ hp.ne', abs_of_pos hp] at he
    exact he
  have hun : ‖‖x‖⁻¹ • x.val‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    exact inv_mul_cancel₀ hp.ne'
  rw [residueDiff_transport v _ g hg F _ a ha, norm_mul]
  exact (mul_le_mul_of_nonneg_left (h _ (inv_nonneg.mpr hp.le) hsmall _ hun s hs)
    (norm_nonneg a)).trans (scaled_power_bound h1 hC _ k (hσ s hs))

theorem smooth_lattice_decay (m k : ℕ) {A : Set ℂ} (hA : IsCompact A)
    {σ : ℝ} (hσ : ∀ s ∈ A, σ ≤ s.re) :
    ∃ C B : ℝ, 0 ≤ C ∧ ∀ x : ArchLattice K J, B ≤ ‖x‖ → ∀ s ∈ A,
      ‖(latticeDiff K J m)^[k] (smoothZetaTerm W J s) x‖ ≤
        C * ‖x‖ ^ (-((Module.finrank ℚ K : ℝ) * σ + k)) :=
  smooth_residue_decay W J (residueRep (latticeCoords K J) m) k hA hσ

end FormalDerivativeRiemann.Dedekind
