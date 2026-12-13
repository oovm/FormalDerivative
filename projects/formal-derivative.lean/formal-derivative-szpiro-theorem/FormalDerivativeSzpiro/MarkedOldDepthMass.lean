import FormalDerivativeSzpiro.MarkedLiftingPlaces

/-! With a degree avoiding the small residue primes, the full old
multiplicity, not just its first layer, is paid by the degree alone. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

variable {x : K} {n : ℕ}

theorem rough_degree_lifting (P : Place K) (hh : 0 < logHeight₁ x)
    (ht : 0 < ord P (x-1)) (hn : 0 < n)
    (hc : n.Coprime (Module.finrank ℚ K + 1).factorial) :
    ord P (x^n-1) = ord P (x-1) + ord P (n:K) := by
  rcases lt_or_ge (Module.finrank ℚ K + 1) (belowPrime P) with hl|hl
  · exact large_prime_lifting P hl hh ht hn
  have hd := Nat.dvd_factorial (belowPrime_prime P).pos hl
  have hm : ((Module.finrank ℚ K + 1).factorial : 𝓞 K) ∈ P.asIdeal :=
    P.asIdeal.mem_of_dvd (Nat.cast_dvd_cast hd) (Int.absNorm_under_mem P.asIdeal)
  have hb := (cast_mem P (Nat.factorial_ne_zero _)).mpr hm
  have hu := cast_coprime P (Int.natCast_ne_zero.mpr hn.ne')
    (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _)) hc.isCoprime
  simp only [Int.natAbs_natCast] at hu
  have hz := hu.resolve_right hb.ne'
  have hx : x ≠ 1 := by simpa using positive_height_power_ne_one hh (by decide : 0 < 1)
  rw [hz,add_zero]
  apply contact_unit_degree hx ht
  rw [ord_spec P (Nat.cast_ne_zero.mpr hn.ne'),hz,neg_zero,WithZero.exp_zero]

theorem geometric_old_depth (P : Place K) (hh : 0 < logHeight₁ x) (ht : 0 < ord P (x-1))
    (hn : 0 < n) (hl : Module.finrank ℚ K + 1 < belowPrime P ∨
      n.Coprime (Module.finrank ℚ K + 1).factorial) :
    ord P (powerSum x n) = ord P (n:K) := by
  have he := hl.elim (fun h => large_prime_lifting P h hh ht hn)
    (fun h => rough_degree_lifting P hh ht hn h)
  have h1 := positive_height_power_ne_one hh hn
  have hx : x ≠ 1 := fun h => h1 (by rw [h,one_pow])
  have hf : x^n-1 = (x-1)*powerSum x n := by linear_combination -(powerSum_factor x n)
  rw [hf,ord_mul P (sub_ne_zero.mpr hx) (powerSum_ne_zero h1)] at he
  exact add_left_cancel he

noncomputable def oldDepthMass (x : K) (n : ℕ) (P : Place K) : ℝ :=
  if 0 < ord P (x-1) then (ord P (powerSum x n) : ℝ) * weight P else 0

theorem geometric_old_mass (hh : 0 < logHeight₁ x) (hn : 0 < n)
    (S : Set (Place K)) (hs : ∀ P ∈ S, Module.finrank ℚ K + 1 < belowPrime P ∨
      n.Coprime (Module.finrank ℚ K + 1).factorial) :
    (∑ᶠ P : Place K, S.indicator (oldDepthMass x n) P) ≤
      (Module.finrank ℚ K : ℝ) * Real.log n := by
  have he (P : Place K) : S.indicator (oldDepthMass x n) P =
      if P ∈ S ∧ 0 < ord P (x-1) then castTerm n P else 0 := by
    by_cases h : P ∈ S
    · rw [Set.indicator_of_mem h,oldDepthMass]
      by_cases ht : 0 < ord P (x-1)
      · simp [h,ht,geometric_old_depth P hh ht hn (hs P h),castTerm]
      · simp [ht]
    · simp [h]
  have hf : Function.HasFiniteSupport (S.indicator (oldDepthMass x n)) := by
    refine Set.Finite.subset (cast_finite hn.ne') ?_
    intro P hP
    change S.indicator (oldDepthMass x n) P ≠ 0 at hP
    rw [he] at hP
    split at hP
    · exact hP
    · exact (hP rfl).elim
  rw [← cast_sum K hn.ne']
  apply finsum_le_finsum hf (cast_finite hn.ne')
  intro P
  rw [he]
  split
  · exact le_rfl
  · exact mul_nonneg (by exact_mod_cast cast_nonneg P hn.ne') (weight_nonneg P)

theorem rough_degree_old_mass (hh : 0 < logHeight₁ x) (hn : 0 < n)
    (hc : n.Coprime (Module.finrank ℚ K + 1).factorial) :
    (∑ᶠ P : Place K, oldDepthMass x n P) ≤ (Module.finrank ℚ K : ℝ) * Real.log n := by
  simpa only [Set.indicator_univ] using
    geometric_old_mass hh hn Set.univ (fun _ _ => Or.inr hc)

end FormalDerivative.Szpiro.FieldProfile.Line
