import FormalDerivativeCollatz.PrefixOscillation
import FormalDerivativeCollatz.ConePreimage
import Mathlib.MeasureTheory.Function.Floor

/-! Stable prefixes are preserved almost everywhere under division by
three and pointwise under any integral power of two. -/

namespace FormalDerivativeCollatz

open Set MeasureTheory Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000

def stableSet (P : ℕ → Prop) : Set ℝ := {x | 0 < x ∧ PrefixStable P x}

def PullsInto (S : Set ℝ) (u : ℝ) : Prop :=
  0 < u ∧ ∀ᵐ x : ℝ, u*x ∈ S → x ∈ S

variable {P : ℕ → Prop} {S : Set ℝ} {u v : ℝ}

theorem measurable_stableSet (P : ℕ → Prop) : MeasurableSet (stableSet P) := by
  have hm (j : ℕ) : MeasurableSet {x : ℝ | P (dyadicPrefix x j)} :=
    (show Measurable fun x => dyadicPrefix x j from
      (measurable_const.mul measurable_id).nat_floor) (Set.to_countable {n | P n}).measurableSet
  have he : stableSet P = Ioi 0 ∩ ⋃ N : ℕ, ⋂ j ≥ N, {x : ℝ | P (dyadicPrefix x j)} := by
    ext x
    simp only [stableSet,PrefixStable,mem_ofPred_eq,eventually_atTop,mem_inter_iff,
      mem_Ioi,mem_iUnion,mem_iInter]
  rw [he]
  exact measurableSet_Ioi.inter (MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hm j)

theorem ae_mul_transfer {p : ℝ → Prop} (h : ∀ᵐ x : ℝ, p x) (hu : 0 < u) :
    ∀ᵐ x : ℝ, p (u*x) := by
  rw [ae_iff] at h ⊢
  change volume ((u * ·) ⁻¹' {x | ¬ p x}) = 0
  rw [Real.volume_preimage_mul_left hu.ne',h,mul_zero]

theorem PullsInto.mul (hu : PullsInto S u) (hv : PullsInto S v) : PullsInto S (u*v) := by
  refine ⟨mul_pos hu.1 hv.1,?_⟩
  filter_upwards [ae_mul_transfer hu.2 hv.1,hv.2] with x ha hb hx
  rw [mul_assoc] at hx
  exact hb (ha hx)

theorem PullsInto.pow (hu : PullsInto S u) (n : ℕ) : PullsInto S (u^n) := by
  induction n with
  | zero => exact ⟨by simp,Eventually.of_forall fun x => by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hu

theorem ae_odd_prefixes :
    ∀ᵐ x : ℝ, 0 < x → ∃ᶠ j in atTop, Odd (dyadicPrefix x j) := by
  classical
  have hn : ∀ᵐ x : ℝ, ∀ N : ℕ, ¬ (0 < x ∧ ∀ j ≥ N, ¬ Odd (dyadicPrefix x j)) := by
    apply ae_all_iff.mpr
    intro N
    rw [ae_iff]
    simp only [not_not]
    apply null_of_missing_prefix_cells
    intro x hx
    refine ⟨hx.1,fun B => ?_⟩
    have ht := hx.2 (N+B) (by omega)
    rw [Nat.odd_iff] at ht
    refine ⟨N+B,by omega,dyadicPrefix x (N+B)+1,by omega,by omega,?_⟩
    intro y hy he
    have h := hy.2 (N+B) (by omega)
    rw [Nat.odd_iff,he] at h
    omega
  filter_upwards [hn] with x hx hp
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  exact hx N ⟨hp,hN⟩

theorem OrbitInvariant.pulls_three (hP : OrbitInvariant P) :
    PullsInto (stableSet P) 3 := by
  refine ⟨by norm_num,?_⟩
  filter_upwards [ae_mul_transfer (ae_prefix_neighbors P) (by norm_num : (0:ℝ) < 3),
    ae_odd_prefixes] with x hn ho hx
  have hp : 0 < x := pos_of_mul_pos_right hx.1 (by norm_num)
  exact ⟨hp,hP.stable_third (ho hp) (hn hx.1 hx.2)⟩

theorem pulls_two (P : ℕ → Prop) : PullsInto (stableSet P) 2 ∧ PullsInto (stableSet P) (2⁻¹) := by
  constructor
  · refine ⟨by norm_num,Eventually.of_forall fun x hx =>
      ⟨pos_of_mul_pos_right hx.1 (by norm_num),(prefix_stable_double P x).mp hx.2⟩⟩
  · refine ⟨by norm_num,Eventually.of_forall fun x hx =>
      ⟨pos_of_mul_pos_right hx.1 (by norm_num),?_⟩⟩
    simpa using (prefix_stable_double P (2⁻¹*x)).mpr hx.2

theorem OrbitInvariant.dense_prefix_scales (hP : OrbitInvariant P)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ u : ℝ, PullsInto (stableSet P) u ∧ a < u ∧ u < b := by
  obtain ⟨q,i,j,hl,hu⟩ := dyadic_ternary_log_bracket (neg_lt_neg (Real.log_lt_log ha hab))
  have hw := (((pulls_two P).1.pow i).mul (hP.pulls_three.pow q)).mul ((pulls_two P).2.pow j)
  refine ⟨_,hw,?_,?_⟩
  · rw [← Real.log_lt_log_iff ha hw.1,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_pow,Real.log_inv]
    linarith
  · rw [← Real.log_lt_log_iff hw.1 (ha.trans hab),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_pow,Real.log_inv]
    linarith

end FormalDerivativeCollatz
