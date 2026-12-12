import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# A finite Fourier separation test

Indices include the neighbours of the box. A positive coefficient
marks an interior index; the Laplacian may be negative outside.
-/

noncomputable section

namespace FormalDerivativeSchanuel.FourierSeparation

variable {ι χ γ : Type*} [Fintype ι] [Fintype χ]

/-- Real part of a Fourier correlation, with two coefficient sequences. -/
def energy (K : χ → ι → ι → ℝ) (c d : ι → ℝ) (x : χ) : ℝ :=
  ∑ i, ∑ j, c i * d j * K x i j

theorem sum_energy (K : χ → ι → ι → ℝ) (c d : ι → ℝ) :
    ∑ x, energy K c d x = ∑ i, ∑ j, c i * d j * ∑ x, K x i j := by
  unfold energy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- If every sample has spectral value above the box eigenvalue,
some interior index and a (possibly exterior) neighbour in its
constraint fibre have different observations. -/
theorem separating_pair
    (A : ι → γ) (e : ι → ℝ) (K : χ → ι → ι → ℝ)
    (c d : ι → ℝ) (L : χ → ℝ) (lam : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ j, d j ≤ lam * c j)
    (horth : ∀ i j, A i ≠ A j → ∑ x, K x i j = 0)
    (hphase : ∀ i j, A i = A j → e i = e j → 0 ≤ ∑ x, K x i j)
    (hdiag : ∃ i, 0 < c i ∧ 0 < ∑ x, K x i i)
    (hnorm : ∀ x, 0 ≤ energy K c c x)
    (hspectral : ∀ x, energy K c d x = L x * energy K c c x)
    (hfar : ∀ x, lam < L x) :
    ∃ i j, 0 < c i ∧ A i = A j ∧ e i ≠ e j := by
  classical
  by_contra! hfail
  have hpos (i j : ι) : 0 ≤ c i * ∑ x, K x i j := by
    rcases (hc i).eq_or_lt with hz | hi
    · rw [← hz, zero_mul]
    by_cases he : A i = A j
    · exact mul_nonneg hi.le (hphase i j he (hfail i j hi he))
    · rw [horth i j he, mul_zero]
  have htotal : 0 < ∑ x, energy K c c x := by
    rw [sum_energy]
    obtain ⟨a, ha, hka⟩ := hdiag
    have hh (i j : ι) : 0 ≤ c i * c j * ∑ x, K x i j := by
      rw [mul_right_comm]
      exact mul_nonneg (hpos i j) (hc j)
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hh i j)
      ⟨a, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun j _ => hh a j)
      ⟨a, Finset.mem_univ _, mul_pos (mul_pos ha ha) hka⟩
  have hupper : ∑ x, energy K c d x ≤ lam * ∑ x, energy K c c x := by
    rw [sum_energy, sum_energy, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := mul_le_mul_of_nonneg_left (hd j) (hpos i j)
    linarith
  have hex : ∃ x, 0 < energy K c c x := by
    by_contra! hnonpos
    exact htotal.not_ge (Finset.sum_nonpos fun x _ => hnonpos x)
  obtain ⟨a, ha⟩ := hex
  apply (not_lt_of_ge hupper)
  rw [Finset.mul_sum]
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨a, Finset.mem_univ _, ?_⟩
  · rw [hspectral]
    exact mul_le_mul_of_nonneg_right (hfar x).le (hnorm x)
  · rw [hspectral]
    exact mul_lt_mul_of_pos_right (hfar a) ha

/-- An interior point minus a point of the one-step enlarged box has
coordinate bound M, including the two boundary faces 0 and M+1. -/
theorem short_witness {ν : Type*} {G : Type*} [AddCommGroup G]
    (A : (ν → ℤ) →+ G) (e : (ν → ℤ) →+ ℝ) (p : ι → ν → ℤ)
    (K : χ → ι → ι → ℝ) (c d : ι → ℝ) (L : χ → ℝ) (lam : ℝ) (M : ℕ)
    (hbox : ∀ i k, 0 ≤ p i k ∧ p i k ≤ (M : ℤ) + 1)
    (hinside : ∀ i, 0 < c i → ∀ k, 1 ≤ p i k ∧ p i k ≤ (M : ℤ))
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ j, d j ≤ lam * c j)
    (horth : ∀ i j, A (p i) ≠ A (p j) → ∑ x, K x i j = 0)
    (hphase : ∀ i j, A (p i) = A (p j) → e (p i) = e (p j) → 0 ≤ ∑ x, K x i j)
    (hdiag : ∃ i, 0 < c i ∧ 0 < ∑ x, K x i i)
    (hnorm : ∀ x, 0 ≤ energy K c c x)
    (hspectral : ∀ x, energy K c d x = L x * energy K c c x)
    (hfar : ∀ x, lam < L x) :
    ∃ z : ν → ℤ, A z = 0 ∧ e z ≠ 0 ∧ ∀ k, |z k| ≤ (M : ℤ) := by
  obtain ⟨i, j, hi, hij, he⟩ := separating_pair (A ∘ p) (e ∘ p) K c d L lam
    hc hd horth hphase hdiag hnorm hspectral hfar
  refine ⟨p i - p j, ?_, ?_, ?_⟩
  · rw [map_sub]
    exact sub_eq_zero.mpr hij
  · rw [map_sub]
    exact sub_ne_zero.mpr he
  · intro k
    obtain ⟨hi₁, hi₂⟩ := hinside i hi k
    obtain ⟨hj₁, hj₂⟩ := hbox j k
    rw [Pi.sub_apply, abs_le]
    omega

end FormalDerivativeSchanuel.FourierSeparation
