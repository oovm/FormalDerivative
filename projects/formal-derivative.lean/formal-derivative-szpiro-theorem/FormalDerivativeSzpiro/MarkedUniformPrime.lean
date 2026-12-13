import FormalDerivativeSzpiro.MarkedArchSelection

/-! Fix the entire range of prime degrees before seeing the point.
The same prime then controls the archimedean loss and the full old depth. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

private theorem large_prime_set (L r : ℕ) :
    ∃ (B : ℕ) (S : Finset ℕ), 0 < B ∧ S.card = r ∧
      ∀ n ∈ S, n.Prime ∧ L < n ∧ n ≤ B := by
  induction r with
  | zero => exact ⟨1,∅,by decide,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨B,S,_,hs,ht⟩ := ih
    obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (max L B + 1)
    have hL : L < p := by omega
    have hB : B < p := by omega
    have hn : p ∉ S := fun h => hB.not_ge (ht p h).2.2
    refine ⟨p,insert p S,hq.pos,by rw [card_insert_of_notMem hn,hs],?_⟩
    intro n hh
    rcases mem_insert.mp hh with rfl|hh
    · exact ⟨hq,hL,le_rfl⟩
    obtain ⟨ha,hb,hc⟩ := ht n hh
    exact ⟨ha,hb,hc.trans hB.le⟩

theorem uniform_prime_selection (K : Type*) [Field K] [NumberField K] (L : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ x : K, ∃ n : ℕ, n.Prime ∧ L < n ∧
      Module.finrank ℚ K + 1 < n ∧ n ≤ B ∧
      ∀ v : InfinitePlace K, (2*(B:ℝ))⁻¹ ≤ v (powerSum x n) := by
  obtain ⟨B,S,hB,hs,hr⟩ := large_prime_set (max L (Module.finrank ℚ K + 1))
    (Fintype.card (InfinitePlace K) + 1)
  refine ⟨B,hB,?_⟩
  intro x
  obtain ⟨n,hn,ha⟩ := common_arch_degree x S hB (by omega)
    (fun i hi => ⟨(hr i hi).1.pos,(hr i hi).2.2⟩)
    (fun i hi j hj hne => (Nat.coprime_primes (hr i hi).1 (hr j hj).1).mpr hne)
  obtain ⟨hp,hl,hu⟩ := hr n hn
  exact ⟨n,hp,lt_of_le_of_lt (le_max_left _ _) hl,lt_of_le_of_lt (le_max_right _ _) hl,hu,ha⟩

theorem simultaneous_old_arch_bound (K : Type*) [Field K] [NumberField K] (L : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ x : K, 0 < logHeight₁ x →
      ∃ n : ℕ, n.Prime ∧ L < n ∧ Module.finrank ℚ K + 1 < n ∧ n ≤ B ∧
        powerArchMass x n ≤ totalWeight K * Real.log (2*(B:ℝ)) ∧
        (∑ᶠ P : Place K, oldDepthMass x n P) ≤ (Module.finrank ℚ K : ℝ) * Real.log B := by
  obtain ⟨B,hB,h⟩ := uniform_prime_selection K L
  refine ⟨B,hB,?_⟩
  intro x hh
  obtain ⟨n,hp,hl,hd,hb,ha⟩ := h x
  refine ⟨n,hp,hl,hd,hb,powerArchMass_le hB ha,?_⟩
  exact (rough_degree_old_mass hh hp.pos (hp.coprime_factorial_of_lt hd)).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hp.pos)
      (by exact_mod_cast hb)) (Nat.cast_nonneg _))

end FormalDerivative.Szpiro.FieldProfile.Line
