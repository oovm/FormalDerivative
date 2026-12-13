import FormalDerivativeElementary.JointBalance
import Mathlib.Data.Fintype.BigOperators

/-! The graph of the transpose records both the shared columns and the
individual tolerances. The same row combination tests both costs. -/
namespace FormalDerivativeElementary.JointBalance

open Finset
set_option autoImplicit false

variable {I P : Type*} [Fintype I] [Fintype P]

private noncomputable def graphRows (D : I → P → ℝ) :
    (I → ℝ) →ₗ[ℝ] (P ⊕ I → ℝ) where
  toFun w := Sum.elim (fun p => ∑ i, w i * D i p) w
  map_add' x y := by
    funext k
    cases k <;> simp [add_mul, sum_add_distrib]
  map_smul' c x := by
    funext k
    cases k <;> simp [mul_assoc, mul_sum]

private noncomputable def rhs (b : I → ℝ) : (P ⊕ I → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x (.inr i) * b i
  map_add' x y := by simp [add_mul, sum_add_distrib]
  map_smul' c x := by simp [mul_assoc, mul_sum]

private theorem eval_graph (D : I → P → ℝ) (w : I → ℝ) (u : P ⊕ I → ℝ) :
    ∑ k, graphRows D w k * u k =
      ∑ i, w i * ((∑ p, D i p * u (.inl p)) + u (.inr i)) := by
  simp only [Fintype.sum_sum_type, graphRows, LinearMap.coe_mk, AddHom.coe_mk,
    Sum.elim_inl, Sum.elim_inr, mul_add, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- One simultaneous correction exists iff every linear combination fits
the sum of its coordinate budget and its residual budget. -/
theorem simultaneous_iff (D : I → P → ℝ) (b : I → ℝ) (r : P → ℝ) (e : I → ℝ)
    (hr : ∀ p, 0 ≤ r p) (he : ∀ i, 0 ≤ e i) :
    (∃ t : P → ℝ, (∀ p, |t p| ≤ r p) ∧
      ∀ i, |b i - ∑ p, D i p * t p| ≤ e i) ↔
    ∀ w : I → ℝ, |∑ i, w i * b i| ≤
      (∑ p, r p * |∑ i, w i * D i p|) + ∑ i, e i * |w i| := by
  classical
  let R : P ⊕ I → ℝ := Sum.elim r e
  have hR : ∀ k, 0 ≤ R k := by rintro (p|i); exact hr p; exact he i
  have aux := bounded_representation (LinearMap.range (graphRows D)) (rhs b) R hR
  have htest : ∀ w, (∑ k, R k * |graphRows D w k|) =
      (∑ p, r p * |∑ i, w i * D i p|) + ∑ i, e i * |w i| := by
    intro w
    rw [Fintype.sum_sum_type]
    rfl
  constructor
  · rintro ⟨t,ht,hb⟩ w
    let u : P ⊕ I → ℝ := Sum.elim t (fun i => b i - ∑ p, D i p * t p)
    rw [← htest]
    apply aux.mp _ _ (LinearMap.mem_range_self _ w)
    refine ⟨u, ?_, ?_⟩
    · rintro (p|i); exact ht p; exact hb i
    · rintro _ ⟨v,rfl⟩
      rw [eval_graph]
      change _ = ∑ i, v i * b i
      exact sum_congr rfl fun i _ => by simp [u]
  · intro h
    obtain ⟨u,hu,huv⟩ := aux.mpr (by
      rintro _ ⟨w,rfl⟩
      rw [htest]
      exact h w)
    refine ⟨fun p => u (.inl p), fun p => hu (.inl p), fun i => ?_⟩
    let w : I → ℝ := fun j => if j = i then 1 else 0
    have hv := huv _ (LinearMap.mem_range_self (graphRows D) w)
    rw [eval_graph] at hv
    change _ = ∑ j, w j * b j at hv
    simp [w, ite_mul] at hv
    rw [← hv, add_sub_cancel_left]
    exact hu (.inr i)

/-- Specialize to the defect table with a unit baseline and exact balance. -/
theorem exact_balance_iff (D : I → P → ℝ) (r : P → ℝ) (hr : ∀ p, 0 ≤ r p) :
    (∃ t : P → ℝ, (∀ p, |t p| ≤ r p) ∧
      ∀ i, ∑ p, (1 + t p) * D i p = 0) ↔
    ∀ w : I → ℝ, |∑ i, w i * (∑ p, D i p)| ≤ ∑ p, r p * |∑ i, w i * D i p| := by
  have h := simultaneous_iff (fun i p => -D i p) (fun i => ∑ p, D i p)
    r (fun _ => 0) hr (fun _ => le_rfl)
  simp only [neg_mul, mul_neg, sum_neg_distrib, sub_neg_eq_add, abs_nonpos_iff,
    abs_neg, zero_mul, sum_const_zero, add_zero] at h
  simp only [add_mul, one_mul, sum_add_distrib]
  simpa only [mul_comm] using h

end FormalDerivativeElementary.JointBalance
