import FormalDerivativeRiemann.DedekindBilinearObstruction

/-! Split the actual moving square into its diagonal and its signed
complement. The unit pair already sees the entire ideal count. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def bilinearEntry (n i j : ℕ) : ℝ :=
  (normInverse K i).re * ((normInverse K j).re *
    ∑ k ∈ Icc 1 (n/(i*j)), ‖normCount K k‖)

noncomputable def bilinearDiagonal (n : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 n.sqrt, bilinearEntry K n i i

noncomputable def bilinearCross (n : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 n.sqrt, ∑ j ∈ (Icc 1 n.sqrt).erase i, bilinearEntry K n i j

theorem bilinear_split (n : ℕ) :
    inverseBilinear K n = ((bilinearDiagonal K n + bilinearCross K n : ℝ) : ℂ) := by
  have eq : bilinearDiagonal K n + bilinearCross K n =
      ∑ i ∈ Icc 1 n.sqrt, ∑ j ∈ Icc 1 n.sqrt, bilinearEntry K n i j := by
    rw [bilinearDiagonal,bilinearCross,← sum_add_distrib]
    exact sum_congr rfl fun i hi => add_sum_erase _ (bilinearEntry K n i) hi
  rw [eq]
  simp only [inverseBilinear,bilinearEntry,ofReal_sum,ofReal_mul,normInverse_real,
    normCount_real,Finset.mul_sum]

theorem bilinearDiagonal_lower {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, ‖normCount K k‖ ≤ bilinearDiagonal K n := by
  have h1 : 1 ∈ Icc 1 n.sqrt := mem_Icc.mpr ⟨le_rfl,Nat.le_sqrt.mpr (by simpa using hn)⟩
  have hnonneg (i : ℕ) : 0 ≤ bilinearEntry K n i i := by
    rw [bilinearEntry,← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)
  have h := single_le_sum (f := fun i => bilinearEntry K n i i) (fun i _ => hnonneg i) h1
  change _ ≤ ∑ i ∈ Icc 1 n.sqrt, bilinearEntry K n i i
  exact le_trans (by simp [bilinearEntry,normInverse_one]) h

end FormalDerivativeRiemann.Dedekind
