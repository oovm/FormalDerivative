import FormalDerivativeRiemann.DedekindEdgeDifference

/-! The endpoint subtraction makes the center exactly the prime-block coefficient. Its increment contains only the signed inverse mean. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def edgeCut (n : ℕ) (z : ℂ) : ℂ :=
  (∑ k ∈ Icc 1 n, normInverse K k * (k:ℂ)^(-z-1)) -
    inversePartial K n * (n:ℂ)^(-z-1)

theorem edgeCut_zero (n : ℕ) : edgeCut K n 0 = (blockCoefficient K n : ℂ) := by
  rw [edgeCut,blockCoefficient_eq,ofReal_sum,inversePartial,Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [neg_zero,zero_sub,cpow_neg,cpow_one,ofReal_mul,ofReal_sub,normInverse_real,one_div,ofReal_inv,ofReal_natCast]
  ring

theorem edgeCut_succ (n : ℕ) (z : ℂ) :
    edgeCut K (n+1) z - edgeCut K n z =
      inversePartial K n * ((n:ℂ)^(-z-1) - ((n+1:ℕ):ℂ)^(-z-1)) := by
  unfold edgeCut inversePartial
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1),Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  ring

theorem edgeCut_entire {n : ℕ} (hn : 0 < n) : Differentiable ℂ (edgeCut K n) := by
  have h (t : ℕ) (ht : 0 < t) : Differentiable ℂ (fun z : ℂ => (t:ℂ)^(-z-1)) :=
    (differentiable_id.neg.sub_const 1).const_cpow (Or.inl (Nat.cast_ne_zero.mpr ht.ne'))
  exact (Differentiable.fun_sum (fun k hk => (differentiable_const _).mul
    (h k (mem_Icc.mp hk).1))).sub ((differentiable_const _).mul (h n hn))

theorem edgeCut_increment {n : ℕ} (hn : 0 < n) {ε : ℝ} (he : 0 ≤ ε)
    (hm : ‖inversePartial K n‖ ≤ ε * n) {z : ℂ} (hz : ‖z‖ < 1) :
    |z.re| * ‖edgeCut K (n+1) z - edgeCut K n z‖ ≤
      8 * ε * |((n+1:ℕ):ℝ)^(-z.re) - (n:ℝ)^(-z.re)| := by
  rw [edgeCut_succ,norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
    (abs_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (edge_adjacent hz hn) he]

theorem edgeCut_variation {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) {ε : ℝ} (he : 0 ≤ ε)
    (hM : ∀ i ≥ m, ‖inversePartial K i‖ ≤ ε * i) {z : ℂ} (hz : ‖z‖ < 1) :
    |z.re| * ‖edgeCut K n z - edgeCut K m z‖ ≤
      8 * ε * |(n:ℝ)^(-z.re) - (m:ℝ)^(-z.re)| := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp := hm.trans_le hn
    have h := edgeCut_increment K hp he (hM n hn) hz
    have ht := mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub (edgeCut K (n+1) z) (edgeCut K n z) (edgeCut K m z))
      (abs_nonneg z.re)
    have hsum := add_le_add h ih
    rw [mul_add] at ht
    refine (ht.trans hsum).trans ?_
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast hn
    have hns : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ n
    rcases le_total (-z.re) 0 with hle|hle
    · have h1 := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hm) hmn hle
      have h2 := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hp) hns hle
      rw [abs_of_nonpos (sub_nonpos.mpr h2),abs_of_nonpos (sub_nonpos.mpr h1),
        abs_of_nonpos (sub_nonpos.mpr (h2.trans h1))]
      exact le_of_eq (by ring)
    · have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hmn hle
      have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) hns hle
      rw [abs_of_nonneg (sub_nonneg.mpr h2),abs_of_nonneg (sub_nonneg.mpr h1),
        abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
      exact le_of_eq (by ring)

end FormalDerivativeRiemann.Dedekind
