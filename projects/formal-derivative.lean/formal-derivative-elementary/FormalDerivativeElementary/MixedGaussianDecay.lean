import FormalDerivativeElementary.MixedGaussian
import FormalDerivativeElementary.LatticeGaussianDecay

/-! Uniform quadratic decay with independently scaled real and complex places. -/
namespace FormalDerivativeElementary
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Finset
open scoped Classical Real nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K] {a : InfinitePlace K → ℝ}
local notation "R" => {w : InfinitePlace K // IsReal w}
local notation "S" => {w : InfinitePlace K // IsComplex w}

theorem continuous_mixedGaussian (a : InfinitePlace K → ℝ) : Continuous (mixedGaussian a) := by
  unfold mixedGaussian realGaussian complexGaussian
  fun_prop

theorem mixedGaussian_ne_zero (a : InfinitePlace K → ℝ) (x : mixedSpace K) :
    mixedGaussian a x ≠ 0 := by
  unfold mixedGaussian realGaussian complexGaussian
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _)
    (prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _)

private theorem component_bound {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    (x : ι → F) (w : ι → ℝ) {c : ℝ} (hc : 0 < c) (hw : ∀ i, c ≤ w i) :
    c * ‖x‖^2 ≤ ∑ i, w i * ‖x i‖^2 := by
  let B := ∑ i, w i * ‖x i‖^2
  have hw' (i : ι) := hc.le.trans (hw i)
  have hb : 0 ≤ B := sum_nonneg fun i _ => mul_nonneg (hw' i) (sq_nonneg _)
  have hx : ‖x‖ ≤ Real.sqrt (B / c) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
      (Real.le_sqrt (norm_nonneg _) (div_nonneg hb hc.le)).mpr ((le_div_iff₀ hc).mpr ?_)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)).trans
      (single_le_sum (f := fun j => w j * ‖x j‖^2)
        (fun j _ => mul_nonneg (hw' j) (sq_nonneg _)) (mem_univ i))
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp ((Real.le_sqrt (norm_nonneg _) (div_nonneg hb hc.le)).mp hx)

theorem mixedGaussian_decay (ha : ∀ w, 0 < a w) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, ‖mixedGaussian a x‖ ≤ Real.exp (-c * ‖x‖^2) := by
  obtain ⟨v,_,hv⟩ := exists_min_image univ (fun w => π * (a w)^2) univ_nonempty
  let c := π * (a v)^2
  have hc : 0 < c := mul_pos Real.pi_pos (pow_pos (ha v) _)
  refine ⟨c,hc,fun x => ?_⟩
  let r := fun w : R => π * (a w.val)^2
  let s := fun w : S => 2 * π * (a w.val)^2
  have hr := component_bound x.1 r hc (fun w => hv w.val (mem_univ _))
  have hs := component_bound x.2 s hc (fun w => by
    unfold s
    rw [mul_assoc]
    exact (hv w.val (mem_univ _)).trans (by nlinarith [hc.le.trans (hv w.val (mem_univ _))]))
  have he (w : R) : ‖realGaussian (a w.val) (x.1 w)‖ =
      Real.exp (-(r w * ‖x.1 w‖^2)) := by
    rw [realGaussian, Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
      Real.norm_eq_abs, sq_abs]
    unfold r
    ring_nf
  have hf (w : S) : ‖complexGaussian (a w.val) (x.2 w)‖ =
      Real.exp (-(s w * ‖x.2 w‖^2)) := by
    rw [complexGaussian, Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, Complex.ofReal_re, neg_mul]
  simp only [mixedGaussian, norm_mul, norm_prod, he, hf, ← Real.exp_sum, sum_neg_distrib,
    ← Real.exp_add, Real.exp_le_exp, neg_mul, Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]
    linarith [mul_nonneg hc.le (sq_nonneg ‖x.1‖)]
  · rw [max_eq_left h]
    linarith [mul_nonneg hc.le (sq_nonneg ‖x.2‖)]

variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

theorem mixedGaussian_summable (ha : ∀ w, 0 < a w) :
    Summable fun x : idealLattice K I => mixedGaussian a x.val := by
  obtain ⟨_,hc,h⟩ := mixedGaussian_decay ha
  exact summable_lattice_of_gaussian _ hc h

theorem mixedGaussian_periodization (ha : ∀ w, 0 < a w) :
    Continuous fun x => ∑' n : idealLattice K I, mixedGaussian a (n.val + x) := by
  obtain ⟨_,hc,h⟩ := mixedGaussian_decay ha
  exact continuous_lattice_periodization _ (continuous_mixedGaussian _) hc h

end FormalDerivativeElementary
