import FormalDerivativeCollatz.PhaseBand
import FormalDerivativeCollatz.SlopeGlide

/-! A section meets every infinite odd orbit, hence every tail of it.
Slope tests and strict descent on a section have different conclusions. -/

namespace FormalDerivativeCollatz

open Finset Function Filter
set_option autoImplicit false
set_option maxHeartbeats 800000

def OddSection (P : ℕ → Prop) : Prop :=
  ∀ x a : ℕ → ℕ, (∀ i, 2^a i*x (i+1) = 3*x i+1) →
    (∀ i, Odd (x i)) → ∃ i, P (x i)

def SectionContraction (P : ℕ → Prop) : Prop :=
  ∀ x a : ℕ → ℕ, (∀ i, 2^a i*x (i+1) = 3*x i+1) →
    (∀ i, Odd (x i)) → P (x 0) → ∃ r, P (x r) ∧ prefixSlope a r < 1

def SectionDescent (P : ℕ → Prop) : Prop :=
  ∀ x a : ℕ → ℕ, (∀ i, 2^a i*x (i+1) = 3*x i+1) →
    (∀ i, Odd (x i)) → P (x 0) → x 0 ≠ 1 → ∃ r, P (x r) ∧ x r < x 0

variable {P : ℕ → Prop} {x a : ℕ → ℕ}

theorem OddSection.hit_after (hp : OddSection P)
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i)) (m : ℕ) :
    ∃ j, P (x (m+j)) :=
  hp (fun j => x (m+j)) (fun j => a (m+j))
    (fun j => by rw [← add_assoc]; exact h _) (fun _ => ho _)

theorem OddSection.escape_returns (hp : OddSection P)
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (hi : Injective x) (B N : ℕ) :
    ∃ i ≥ N, P (x i) ∧ (∀ r, B ≤ x (i+r)) ∧
      ∀ r, P (x (i+r)) → 1 ≤ prefixSlope (fun j => a (i+j)) r := by
  have ht := (injective_iff_slope_tendsto h ho).mp hi
  rw [← Nat.cofinite_eq_atTop] at ht
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hi.nat_tendsto_atTop.eventually_ge_atTop B)
  let S : Set ℕ := {i | max m N ≤ i ∧ P (x i)}
  obtain ⟨k,hk⟩ := hp.hit_after h ho (max m N)
  have hs : S.Nonempty := ⟨max m N+k,Nat.le_add_right _ _,hk⟩
  obtain ⟨i,⟨hi',hpi⟩,hmin⟩ := ht.exists_within_forall_le hs
  refine ⟨i,by omega,hpi,fun r => hm _ (by omega),fun r hr => ?_⟩
  have hb := hmin (i+r) ⟨by omega,hr⟩
  rw [prefixSlope_concat] at hb
  exact (le_mul_iff_one_le_right (prefixSlope_pos a i)).mp hb

private theorem odd_bounded_of_repeat (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : ¬ Injective x) : ∃ B, ∀ i, x i ≤ B := by
  have hf : ¬ Injective (fun k : ℕ => shortcut^[k] (x 0)) := by
    intro hf
    apply hi
    have ht : StrictMono (fun r : ℕ => ∑ j ∈ range r, a j) := by
      refine strictMono_nat_of_lt_succ fun r => ?_
      rw [sum_range_succ]
      exact Nat.lt_add_of_pos_right (shortcut_odd_run (ho r) (h r) (ho _)).1
    intro u v he
    rw [← odd_clock_realization h ho u,← odd_clock_realization h ho v] at he
    exact ht.injective (hf he)
  obtain ⟨B,hB⟩ := shortcut_repeat_bounded hf
  exact ⟨B,fun i => by rw [← odd_clock_realization h ho i]; exact hB _⟩

theorem OddSection.no_escape_iff_contraction (hp : OddSection P) :
    NoSummableEscape ↔ SectionContraction P := by
  constructor
  · intro hne x a h ho _
    have hi : ¬ Injective x := fun hi => hne x a h ho (inverse_slope_summable h ho hi)
    obtain ⟨B,hB⟩ := odd_bounded_of_repeat h ho hi
    obtain ⟨m,hm⟩ := contracting_prefix_of_no_escape hne h ho
      (ε := 1/((B:ℝ)+1)) (by positivity)
    obtain ⟨j,hj⟩ := hp.hit_after h ho m
    refine ⟨m+j,hj,?_⟩
    have hb := slope_le_endpoint (x := fun t => x (m+t)) (a := fun t => a (m+t))
      (fun t => by rw [← add_assoc]; exact h _) (fun _ => ho _) j
    rw [prefixSlope_concat]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (hb.trans (show (x (m+j):ℝ) ≤ B+1 by exact_mod_cast (hB _).trans (Nat.le_succ B)))
      (prefixSlope_pos a m).le) ?_
    exact (lt_div_iff₀ (by positivity : (0:ℝ) < B+1)).mp hm
  · intro hg x a h ho hs
    have hi := (injective_iff_inverse_slope_summable h ho).mpr hs
    obtain ⟨i,_,hpi,_,hmin⟩ := hp.escape_returns h ho hi 0 0
    obtain ⟨r,hr,hlt⟩ := hg (fun j => x (i+j)) (fun j => a (i+j))
      (fun j => by rw [← add_assoc]; exact h _) (fun _ => ho _) hpi
    exact hlt.not_ge (hmin r hr)

theorem OddSection.collatz_iff_descent (hp : OddSection P) :
    IntegerCollatz ↔ SectionDescent P := by
  classical
  rw [integerCollatz_iff_odd]
  constructor
  · intro hall x a h ho _ hn
    obtain ⟨i,hi⟩ := hall x a h ho
    obtain ⟨j,hj⟩ := hp.hit_after h ho i
    refine ⟨i+j,hj,?_⟩
    rw [odd_hit_persists h ho hi]
    have := Nat.odd_iff.mp (ho 0)
    omega
  · intro hd x a h ho
    obtain ⟨k,hk⟩ := hp x a h ho
    have he : ∃ n, ∃ i, P (x i) ∧ x i = n := ⟨_,k,hk,rfl⟩
    obtain ⟨i,hpi,hi⟩ := Nat.find_spec he
    by_cases hu : x i = 1
    · exact ⟨i,hu⟩
    obtain ⟨j,hj,hlt⟩ := hd (fun t => x (i+t)) (fun t => a (i+t))
      (fun t => by rw [← add_assoc]; exact h _) (fun _ => ho _) hpi hu
    exact (hlt.not_ge (hi.trans_le (Nat.find_min' he ⟨i+j,hj,rfl⟩))).elim

end FormalDerivativeCollatz
