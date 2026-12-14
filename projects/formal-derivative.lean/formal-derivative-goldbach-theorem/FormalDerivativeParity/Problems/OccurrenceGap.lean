import FormalDerivativeParity.Problems.F2AdjacentCount

/-!
# Occurrence weights for the degree derivative

Index every occurrence of a normalized factor, including repeats. The signed
first moment now sees only irreducibles, without a prime-power remainder.
-/

namespace FormalDerivativeParity.OccurrenceGap

open Polynomial UniqueFactorizationMonoid
open scoped Classical
noncomputable section

variable {ι κ : Type*}

def sign (s : Finset ι) : ℤ := (-1) ^ s.card

def leftDegree (n : ℤ) (w : ι → ℤ) (s : Finset ι) : ℤ :=
  n - ∑ i ∈ s, w i

def first (I : Finset ι) (n : ℤ) (w : ι → ℤ) : ℤ :=
  ∑ s ∈ I.powerset, sign s * leftDegree n w s

theorem zero (I : Finset ι) (h : I.Nonempty) :
    ∑ s ∈ I.powerset, sign s = 0 := by
  simp [sign, Finset.sum_powerset_neg_one_pow_card, h.ne_empty]

theorem first_insert (I : Finset ι) (i : ι) (hi : i ∉ I) (n : ℤ) (w : ι → ℤ) :
    first (insert i I) n w = (∑ s ∈ I.powerset, sign s) * w i := by
  unfold first
  rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  have h : i ∉ s := fun h => hi (Finset.mem_powerset.mp hs h)
  simp only [sign, leftDegree, Finset.card_insert_of_notMem h, Finset.sum_insert h, pow_succ]
  ring

theorem first_vanish (I : Finset ι) (h : 1 < I.card) (n : ℤ) (w : ι → ℤ) :
    first I n w = 0 := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hp : (I.erase i).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hi]; omega)
  conv_lhs => arg 1; rw [← Finset.insert_erase hi]
  rw [first_insert _ _ (Finset.notMem_erase _ _), zero _ hp, zero_mul]

def gap (I : Finset ι) (J : Finset κ) (m n : ℤ)
    (w : ι → ℤ) (z : κ → ℤ) (u v : ℤ) : ℤ :=
  ∑ s ∈ I.powerset, ∑ t ∈ J.powerset,
    sign s * sign t * ((leftDegree m w s - leftDegree n z t - u) *
      (leftDegree m w s - leftDegree n z t - v))

theorem gap_eq (I : Finset ι) (J : Finset κ) (hi : I.Nonempty) (hj : J.Nonempty)
    (m n : ℤ) (w : ι → ℤ) (z : κ → ℤ) (u v : ℤ) :
    gap I J m n w z u v = -2 * first I m w * first J n z := by
  let a := fun s => leftDegree m w s
  let b := fun t => leftDegree n z t
  have expand (s : Finset ι) (t : Finset κ) :
      sign s * sign t * ((leftDegree m w s - leftDegree n z t - u) *
        (leftDegree m w s - leftDegree n z t - v)) =
      (sign s * ((a s - u) * (a s - v))) * sign t +
      sign s * (sign t * (b t * (b t + u + v))) +
      (-2 * (sign s * a s)) * (sign t * b t) := by
    dsimp [a, b]; ring
  unfold gap first
  simp_rw [expand, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, zero J hj, mul_zero, Finset.sum_const_zero, zero_add,
    ← Finset.sum_mul, zero I hi, zero_mul, a, b]

variable {K : Type*} [Field K] [DecidableEq K]

/-- An index is a position in a factor list, not a distinct polynomial. -/
abbrev Index (F : K[X]) := Fin (normalizedFactors F).toList.length

def wt (F : K[X]) (i : Index F) : ℤ :=
  ((normalizedFactors F).toList.get i).natDegree

theorem prod_factors {F : K[X]} (hF : F.Monic) : (normalizedFactors F).prod = F := by
  simpa [hF.leadingCoeff] using Polynomial.leadingCoeff_mul_prod_normalizedFactors F

theorem index_nonempty {F : K[X]} (hF : F.Monic) (dF : 0 < F.natDegree) :
    (Finset.univ : Finset (Index F)).Nonempty := by
  apply Finset.card_pos.mp
  simp only [Index, Finset.card_univ, Fintype.card_fin, Multiset.length_toList]
  by_contra! h
  have hz := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have he := prod_factors hF
  rw [hz, Multiset.prod_zero] at he
  simp [← he] at dF

theorem first_eq {F : K[X]} (hF : F.Monic) (dF : 0 < F.natDegree) :
    first Finset.univ F.natDegree (wt F) =
      if Irreducible F then (F.natDegree : ℤ) else 0 := by
  have hp := Finset.card_pos.mpr (index_nonempty hF dF)
  have hc : (Finset.univ : Finset (Index F)).card = (normalizedFactors F).card := by
    simp [Index]
  by_cases h : Irreducible F
  · simp only [h, ↓reduceIte]
    have hf : normalizedFactors F = {F} := by
      have e := prod_factors hF
      rw [normalizedFactors_irreducible h, Multiset.prod_singleton] at e
      rw [normalizedFactors_irreducible h, e]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hc.trans (by simp [hf]))
    rw [hi]
    refine (first_insert (∅ : Finset (Index F)) i (by simp) F.natDegree (wt F)).trans ?_
    have single : ∀ p ∈ normalizedFactors F, p = F := by simp [hf]
    have hx := single _ (Multiset.mem_toList.mp (List.get_mem (normalizedFactors F).toList i))
    unfold wt
    rw [hx]
    simp [sign]
  · simp only [h, ↓reduceIte]
    apply first_vanish
    by_contra! hh
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (show (normalizedFactors F).card = 1 by omega)
    have hm : a ∈ normalizedFactors F := by simp [ha]
    have he := prod_factors hF
    rw [ha, Multiset.prod_singleton] at he
    exact h (he ▸ (Polynomial.mem_normalizedFactors_iff hF.ne_zero |>.mp hm).1)

/-- The quadratic signed sum on one ordered pair. -/
def pair (P Q : K[X]) (u v : ℤ) : ℤ :=
  gap Finset.univ Finset.univ P.natDegree Q.natDegree (wt P) (wt Q) u v

theorem pair_eq {P Q : K[X]} (hp : P.Monic) (hq : Q.Monic)
    (dp : 0 < P.natDegree) (dq : 0 < Q.natDegree) (u v : ℤ) :
    pair P Q u v = if Irreducible P ∧ Irreducible Q then
      -2 * (P.natDegree : ℤ) * Q.natDegree else 0 := by
  unfold pair
  rw [gap_eq _ _ (index_nonempty hp dp) (index_nonempty hq dq),
    first_eq hp dp, first_eq hq dq]
  by_cases a : Irreducible P <;> by_cases b : Irreducible Q <;> simp [a, b]

end

end FormalDerivativeParity.OccurrenceGap
