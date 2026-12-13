import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A shared correction is one bounded linear functional, restricted to the
space of observations. Zero coordinate budgets are allowed. -/
namespace FormalDerivativeElementary.JointBalance

open Finset
set_option autoImplicit false

variable {P : Type*} [Fintype P]

theorem bounded_representation (S : Submodule ℝ (P → ℝ)) (f : (P → ℝ) →ₗ[ℝ] ℝ)
    (r : P → ℝ) (hr : ∀ p, 0 ≤ r p) :
    (∃ t : P → ℝ, (∀ p, |t p| ≤ r p) ∧ ∀ x ∈ S, ∑ p, x p * t p = f x) ↔
      ∀ x ∈ S, |f x| ≤ ∑ p, r p * |x p| := by
  classical
  constructor
  · rintro ⟨t,ht,he⟩ x hx
    rw [← he x hx]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (ht p) (abs_nonneg _)
  intro h
  let N : (P → ℝ) → ℝ := fun x => ∑ p, r p * |x p|
  have hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x := by
    intro c hc x
    simp only [N, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, mul_sum]
    exact sum_congr rfl fun p _ => mul_left_comm _ _ _
  have subadd : ∀ x y, N (x + y) ≤ N x + N y := by
    intro x y
    unfold N
    rw [← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hr p)
  obtain ⟨g, he, hb⟩ := exists_extension_of_le_sublinear ⟨S, f.comp S.subtype⟩ N hom subadd
    (fun x => (le_abs_self (f x.val)).trans (h x.val x.property))
  let e : P → P → ℝ := fun p q => if q = p then 1 else 0
  refine ⟨fun p => g (e p), ?_, ?_⟩
  · intro p
    have hn : N (e p) = r p := by simp [N, e, apply_ite]
    have hp : N (-e p) = r p := by simpa [N] using hn
    have hneg := hb (-e p)
    rw [map_neg, hp] at hneg
    exact abs_le.mpr ⟨by linarith, (hb _).trans_eq hn⟩
  · intro x hx
    have hexp : ∑ p, x p • e p = x := by
      funext q
      simp [e, mul_ite]
    calc
      _ = g (∑ p, x p • e p) := by simp [map_sum]
      _ = f x := by rw [hexp]; exact he ⟨x,hx⟩

end FormalDerivativeElementary.JointBalance
