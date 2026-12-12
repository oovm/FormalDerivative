import FormalDerivativeSchanuel.AxN1Algebraic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Detecting an exponential polynomial on a curve

The formal exponential derivative acts on the polynomial factors alone.
The curve multipliers are arbitrary nonzero functions; we do not assume
they satisfy the exponential differential equations.
-/

noncomputable section

namespace FormalDerivativeSchanuel.CurveObservation

open FormalDerivative

universe u

variable {K : Type u} [Field K] {ι : Type*}

/-- The polynomial factor of the k-th derivative with varying weight w. -/
def jet (D : K → K) (w p : K) : ℕ → K
  | 0 => p
  | k + 1 => D (jet D w p k) + w * jet D w p k

private theorem sum_deriv (D : K → K) (hD : IsDerivation D) (s : Finset ι) (f : ι → K) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hD.map_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hD.map_add, ih]

/-- Normalize the pivot to one. Subtracting the next observation from
the derivative of the current one eliminates that pivot after correction. -/
theorem zero_of_vanishing (D : K → K) (hD : IsDerivation D)
    (s : Finset ι) (w p f : ι → K)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ r : K, r ≠ 0 → D r ≠ (w i - w j) * r)
    (hf : ∀ i ∈ s, f i ≠ 0)
    (hz : ∀ k < s.card, ∑ i ∈ s, f i * jet D (w i) (p i) k = 0) :
    ∀ i ∈ s, p i = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj] at hz
    have hj' := hf j (Finset.mem_insert_self _ _)
    let r : ι → K := fun i => f i / f j
    let g : ι → K := fun i => D (r i) - (w i - w j) * r i
    have hn (k : ℕ) (hk : k < s.card + 1) :
        ∑ i ∈ insert j s, r i * jet D (w i) (p i) k = 0 := by
      simp only [r, div_eq_mul_inv, mul_right_comm (f _) (f j)⁻¹, ← Finset.sum_mul,
        hz k hk, zero_mul]
    have hg (i : ι) (hi : i ∈ s) : g i ≠ 0 := by
      apply sub_ne_zero.mpr
      exact hsep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_self _ _)
        (fun e => hj (e ▸ hi)) (r i) (div_ne_zero (hf i (Finset.mem_insert_of_mem hi)) hj')
    have hstep (k : ℕ) (hk : k < s.card) :
        ∑ i ∈ s, g i * jet D (w i) (p i) k = 0 := by
      have he : ∑ i ∈ insert j s, g i * jet D (w i) (p i) k =
          D (∑ i ∈ insert j s, r i * jet D (w i) (p i) k) -
          (∑ i ∈ insert j s, r i * jet D (w i) (p i) (k + 1)) +
          w j * ∑ i ∈ insert j s, r i * jet D (w i) (p i) k := by
        rw [sum_deriv D hD, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hD.map_mul, jet]
        unfold g
        ring
      have hgj : g j = 0 := by simp [g, r, div_self hj', hD.map_one]
      rw [hn k (by omega), hn (k + 1) (by omega), hD.map_zero, Finset.sum_insert hj,
        hgj, zero_mul, zero_add, mul_zero, sub_zero, add_zero] at he
      exact he
    have hp := ih g (fun i hi l hl => hsep i (Finset.mem_insert_of_mem hi) l
      (Finset.mem_insert_of_mem hl)) hg hstep
    have h0 := hz 0 (by omega)
    rw [Finset.sum_insert hj, Finset.sum_eq_zero (fun i hi => by rw [jet, hp i hi, mul_zero]),
      add_zero, jet] at h0
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact (mul_eq_zero.mp h0).resolve_left hj'
    · exact hp i his

/-- On a curve, Ax for one pair rules out every nonconstant exact
difference as a logarithmic derivative. -/
theorem no_log_difference [CharZero K] (D : K → K) (hD : IsDerivation D)
    (hdim : Algebra.trdeg ↥(constantSubfield D hD) K < 2)
    {x y : K} (hne : D x ≠ D y) (r : K) (hr : r ≠ 0) :
    D r ≠ (D x - D y) * r := by
  intro he
  have hpair : D (x - y) = D r / r := by rw [hD.map_sub, he, mul_div_cancel_right₀ _ hr]
  have hx : D (x - y) ≠ 0 := by rw [hD.map_sub]; exact sub_ne_zero.mpr hne
  have ha := AxN1Algebraic.algebraicIndependent_pair D hD hr hpair hx
  have hb := ha.comp (ULift.down : ULift.{u} (Fin 2) → Fin 2) ULift.down_injective
  exact hdim.not_ge (by simpa using hb.cardinalMk_le_trdeg)

/-- One of the first |s| observations is nonzero as a function on the
curve, even with variable exponents and arbitrary nonzero multipliers. -/
theorem exists_nonzero [CharZero K] (D : K → K) (hD : IsDerivation D)
    (hdim : Algebra.trdeg ↥(constantSubfield D hD) K < 2)
    (s : Finset ι) (x p f : ι → K) (hx : Set.InjOn (fun i => D (x i)) ↑s)
    (hf : ∀ i ∈ s, f i ≠ 0) (hp : ∃ i ∈ s, p i ≠ 0) :
    ∃ k < s.card, ∑ i ∈ s, f i * jet D (D (x i)) (p i) k ≠ 0 := by
  by_contra! hz
  obtain ⟨i, hi, hne⟩ := hp
  exact hne (zero_of_vanishing D hD s (fun j => D (x j)) p f
    (fun _ ha _ hb hab => no_log_difference D hD hdim (fun e => hab (hx ha hb e))) hf hz i hi)

end FormalDerivativeSchanuel.CurveObservation
