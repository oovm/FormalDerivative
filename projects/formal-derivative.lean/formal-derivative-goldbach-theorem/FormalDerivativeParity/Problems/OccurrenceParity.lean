import FormalDerivativeParity.Problems.F2OccurrenceCount

/-!
# The alternating occurrence sum at a binary target

All sums are integral. The shifted kernel is twice the weight used in the
three-line comparison. The odd-degree mass counts repeated factors separately.
-/

namespace FormalDerivativeParity.OccurrenceGap

open Polynomial F2Leading
open scoped Classical
noncomputable section

variable {ι κ : Type*}

def paritySign (k : ℤ) : ℤ := if k % 2 = 0 then 1 else -1

theorem paritySign_sub (a b : ℤ) :
    paritySign (a - b) = paritySign a * paritySign b := by
  unfold paritySign
  split_ifs <;> omega

def oddMass (I : Finset ι) (w : ι → ℤ) : ℤ :=
  if ∀ i ∈ I, w i % 2 = 1 then 2 ^ I.card else 0

def alternating (I : Finset ι) (n : ℤ) (w : ι → ℤ) : ℤ :=
  ∑ s ∈ I.powerset, sign s * paritySign (leftDegree n w s)

theorem alternating_insert (I : Finset ι) (i : ι) (hi : i ∉ I) (n : ℤ) (w : ι → ℤ) :
    alternating (insert i I) n w = (1 - paritySign (w i)) * alternating I n w := by
  unfold alternating
  rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have h : i ∉ s := fun h => hi (Finset.mem_powerset.mp hs h)
  have rem : leftDegree n w (insert i s) = leftDegree n w s - w i := by
    simp only [leftDegree, Finset.sum_insert h]
    ring
  rw [rem, paritySign_sub]
  simp only [sign, Finset.card_insert_of_notMem h, pow_succ]
  ring

theorem alternating_eq (I : Finset ι) (n : ℤ) (w : ι → ℤ) :
    alternating I n w = paritySign n * oddMass I w := by
  induction I using Finset.induction_on with
  | empty => simp [alternating, sign, leftDegree, oddMass]
  | @insert i I hi ih =>
    rw [alternating_insert I i hi, ih]
    by_cases h : w i % 2 = 1
    · have h' : paritySign (w i) = -1 := by simp [paritySign, h]
      rw [h']
      simp only [oddMass, Finset.forall_mem_insert, h, true_and,
        Finset.card_insert_of_notMem hi, pow_succ]
      split <;> ring
    · have h' : paritySign (w i) = 1 := by
        simp [paritySign, show w i % 2 = 0 by omega]
      simp [h', oddMass, h]

/-- Twice the square with its parity correction. -/
def threeKernel (r t : ℤ) : ℤ := 2 * (t - r)^2 - 1 + paritySign (t - r)

theorem threeKernel_zero_iff (r t : ℤ) :
    threeKernel r t = 0 ↔ t = r - 1 ∨ t = r ∨ t = r + 1 := by
  unfold threeKernel paritySign
  constructor
  · intro h
    by_contra hn
    have bound : t - r ≤ -2 ∨ 2 ≤ t - r := by omega
    have sq : 4 ≤ (t - r)^2 := by rcases bound with h | h <;> nlinarith
    split at h <;> omega
  · rintro (rfl | rfl | rfl) <;> ring_nf <;> norm_num

def threeGap (I : Finset ι) (J : Finset κ) (m n : ℤ)
    (w : ι → ℤ) (z : κ → ℤ) (r : ℤ) : ℤ :=
  ∑ s ∈ I.powerset, ∑ t ∈ J.powerset,
    sign s * sign t * threeKernel r (leftDegree m w s - leftDegree n z t)

theorem threeGap_eq (I : Finset ι) (J : Finset κ) (hi : I.Nonempty)
    (m n : ℤ) (w : ι → ℤ) (z : κ → ℤ) (r : ℤ) :
    threeGap I J m n w z r =
      2 * gap I J m n w z r r +
      paritySign r * paritySign (m - n) * oddMass I w * oddMass J z := by
  have expand (s : Finset ι) (t : Finset κ) :
      sign s * sign t * threeKernel r (leftDegree m w s - leftDegree n z t) =
      2 * (sign s * sign t * ((leftDegree m w s - leftDegree n z t - r) *
        (leftDegree m w s - leftDegree n z t - r))) - sign s * sign t +
      paritySign r * (sign s * paritySign (leftDegree m w s)) *
        (sign t * paritySign (leftDegree n z t)) := by
    rw [threeKernel, paritySign_sub, paritySign_sub]
    ring
  unfold threeGap
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, zero I hi, zero_mul, sub_zero]
  unfold gap
  rw [← alternating, ← alternating, alternating_eq, alternating_eq, paritySign_sub]
  ring

local notation "R" => (ZMod 2)[X]

variable {layer : ℕ → Finset R} {H : R} {m : ℕ}

def oddWeight (P : R) : ℤ := oddMass Finset.univ (wt P)

def oddTotal (layer : ℕ → Finset R) (H : R) (m : ℕ) : ℤ :=
  ∑ P ∈ layer m, if IsCoprime P H then oddWeight P * oddWeight (P + H) else 0

theorem oddTotal_nonneg (layer : ℕ → Finset R) (H : R) (m : ℕ) :
    0 ≤ oddTotal layer H m := by
  have hw (P : R) : 0 ≤ oddWeight P := by
    unfold oddWeight oddMass
    split <;> positivity
  apply Finset.sum_nonneg
  intro P _
  split
  · exact mul_nonneg (hw P) (hw (P + H))
  · exact le_rfl

def threeTotal (layer : ℕ → Finset R) (H : R) (m : ℕ) (r : ℤ) : ℤ :=
  ∑ P ∈ layer m, if IsCoprime P H then
    threeGap Finset.univ Finset.univ P.natDegree (P + H).natDegree (wt P) (wt (P + H)) r
  else 0

/-- On the original ordered pairs, with no normalization or error term. -/
theorem threeTotal_eq (hl : IsMonicLayer layer) (hH : H.Monic)
    (dH : H.natDegree = m + 1) (hm : 1 ≤ m) (r : ℤ) :
    threeTotal layer H m r =
      -4 * (m : ℤ) * (m + 1) * (shortPairs layer (m + 1) H).card -
      paritySign r * oddTotal layer H m := by
  have aux : threeTotal layer H m r =
      2 * total layer H m r r - paritySign r * oddTotal layer H m := by
    unfold threeTotal total oddTotal
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro P hp
    obtain ⟨mp, dp⟩ := hl.mp hp
    have dq := natDegree_add_eq_right_of_natDegree_lt (show P.natDegree < H.natDegree by omega)
    have hs : paritySign ((P.natDegree : ℤ) - (P + H).natDegree) = -1 := by
      rw [show (P.natDegree : ℤ) - (P + H).natDegree = -1 by omega]
      decide
    by_cases hc : IsCoprime P H
    · simp only [hc, ↓reduceIte, threeGap_eq _ _ (index_nonempty mp (by omega)),
        hs, oddWeight, pair]
      ring
    · simp [hc]
  rw [aux, total_eq_count hl hH dH hm]
  ring

/-- With an odd centre the complete signed sum cannot be negative under total failure. -/
theorem threeTotal_nonneg_of_failure (hl : IsMonicLayer layer) (hH : H.Monic)
    (dH : H.natDegree = m + 1) (hm : 1 ≤ m) (r : ℤ) (hr : r % 2 = 1)
    (fail : (shortPairs layer (m + 1) H).card = 0) :
    0 ≤ threeTotal layer H m r := by
  rw [threeTotal_eq hl hH dH hm, fail]
  simpa [paritySign, hr] using oddTotal_nonneg layer H m

end

end FormalDerivativeParity.OccurrenceGap
