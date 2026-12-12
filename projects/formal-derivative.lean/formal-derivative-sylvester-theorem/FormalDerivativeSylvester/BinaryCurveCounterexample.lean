import FormalDerivativeSylvester.BinaryCurve

/-!
# An odd perfect ideal for the finite degree-one exclusion convention

All divisors of the witness are principal, and the only unit is 1. Thus the
sum is independent of any choices made away from these divisors. No finite
degree-one place exists here: requiring one to exist changes the question.
-/

open Polynomial
open scoped RatFunc

noncomputable section

namespace FormalDerivativeSylvester.BinaryCurve

/-- All finite degree-one places over the full constant field, not a selected subset. -/
def linearPlaces : Set (Ideal A) :=
  {J | J.IsMaximal ∧ Nat.card (A ⧸ J) = 2}

theorem linearPlaces_empty : linearPlaces = ∅ := by
  ext J
  exact iff_of_false (fun h => no_binary_quotient J h.2) (Set.notMem_empty J)

theorem nonzero : I ≠ ⊥ := mul_ne_zero prime_P.ne_zero prime_Q.ne_zero

theorem proper : I ≠ ⊤ :=
  fun h => prime_P.not_isUnit (isUnit_of_dvd_one ⟨Q, Ideal.one_eq_top.trans h.symm⟩)

private theorem divisor_of_prime {L J : Ideal A} (hL : Prime L) (h : J ∣ L) :
    J = ⊤ ∨ J = L := by
  obtain ⟨U, hu⟩ := h
  rcases hL.irreducible.isUnit_or_isUnit hu with hj | hU
  · exact Or.inl (Ideal.isUnit_iff.mp hj)
  · have h1 : U = 1 := (Ideal.isUnit_iff.mp hU).trans Ideal.one_eq_top.symm
    rw [h1, mul_one] at hu
    exact Or.inr hu.symm

/-- In particular no extra nonprincipal divisor appears over the base polynomial ring. -/
theorem divisors (J : Ideal A) : J ∣ I ↔ J = ⊤ ∨ J = P ∨ J = Q ∨ J = I := by
  constructor
  · rintro ⟨U, h⟩
    have hp : P ∣ J * U := h ▸ (dvd_mul_right P Q : P ∣ I)
    rcases prime_P.dvd_or_dvd hp with ⟨V, hv⟩ | ⟨V, hv⟩
    · rw [hv, mul_assoc] at h
      have eq := mul_left_cancel₀ prime_P.ne_zero h
      rcases divisor_of_prime prime_Q (show V ∣ Q from ⟨U, eq⟩) with h1 | hQ
      · exact Or.inr (Or.inl (by rw [hv, h1, ← Ideal.one_eq_top, mul_one]))
      · exact Or.inr (Or.inr (Or.inr (by rw [hv, hQ])))
    · rw [hv, mul_left_comm J P V] at h
      have eq := mul_left_cancel₀ prime_P.ne_zero h
      rcases divisor_of_prime prime_Q (show J ∣ Q from ⟨V, eq⟩) with h1 | hQ
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl hQ))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Ideal.dvd_iff_le.mpr le_top
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact dvd_refl _

theorem divisor_sum {R : Type} [AddCommMonoid R] (f : Ideal A → R) :
    letI := idealDivisorFintype I nonzero
    (∑ J : {J : Ideal A // J ∣ I}, f J.val) = f ⊤ + (f P + (f Q + f I)) := by
  classical
  let _ := idealDivisorFintype I nonzero
  have mem (J : Ideal A) : J ∈ ({⊤, P, Q, I} : Finset (Ideal A)) ↔ J ∣ I := by
    simp only [Finset.mem_insert, Finset.mem_singleton, divisors]
  have hp : P ≠ ⊤ := fun h => prime_P.not_isUnit (Ideal.isUnit_iff.mpr h)
  have hq : Q ≠ ⊤ := fun h => prime_Q.not_isUnit (Ideal.isUnit_iff.mpr h)
  have hpi : P ≠ I := by
    intro h
    apply hq
    rw [← Ideal.one_eq_top]
    exact mul_left_cancel₀ prime_P.ne_zero (h.symm.trans (mul_one P).symm)
  have hqi : Q ≠ I := by
    intro h
    apply hp
    rw [← Ideal.one_eq_top]
    exact mul_right_cancel₀ prime_Q.ne_zero (h.symm.trans (one_mul Q).symm)
  refine (Finset.sum_subtype _ mem f).symm.trans ?_
  simp [hp.symm, hq.symm, proper.symm, hpi, hqi, distinct]

/-- On every divisor, the representative must generate that ideal. -/
def GeneratesOnDivisors (ρ : IdealRepresentativeSystem A) : Prop :=
  ∀ J : Ideal A, J ∣ I → Ideal.span {ρ.repr J} = J

private theorem generator_unique {u v : A}
    (h : Ideal.span {u} = Ideal.span {v}) : u = v := by
  obtain ⟨z, hz⟩ := Ideal.span_singleton_eq_span_singleton.mp h
  simpa [unit_eq_one z.isUnit] using hz

theorem product_span : Ideal.span {t * (t + 1)} = I :=
  (Ideal.span_singleton_mul_span_singleton t (t + 1)).symm

theorem principal_divisors (J : Ideal A) (h : J ∣ I) : ∃ x : A, Ideal.span {x} = J := by
  rcases (divisors J).mp h with rfl | rfl | rfl | rfl
  · exact ⟨1, Ideal.span_singleton_eq_top.mpr isUnit_one⟩
  · exact ⟨t, rfl⟩
  · exact ⟨t+1, rfl⟩
  · exact ⟨_, product_span⟩

open Classical in
/-- Use the generator wherever a nonzero principal ideal has one. -/
def representatives : IdealRepresentativeSystem A where
  repr J := if h : ∃ x : A, Ideal.span {x} = J ∧ x ≠ 0 then h.choose else 1
  repr_top := by
    split
    · rename_i h
      exact unit_eq_one (Ideal.span_singleton_eq_top.mp h.choose_spec.1)
    · rfl
  repr_ne_zero J _ := by
    split
    · rename_i h
      exact h.choose_spec.2
    · exact one_ne_zero

theorem representatives_generate : GeneratesOnDivisors representatives := by
  intro J hJ
  obtain ⟨x, hx⟩ := principal_divisors J hJ
  have hx0 : x ≠ 0 := by
    intro h
    have hbot := hx.symm.trans (Ideal.span_singleton_eq_bot.mpr h)
    exact nonzero (Ideal.dvd_iff_le.mp hJ |>.trans hbot.le |>.antisymm bot_le)
  have he : ∃ x : A, Ideal.span {x} = J ∧ x ≠ 0 := ⟨x, hx, hx0⟩
  simp only [representatives, dite_eq_left he]
  exact he.choose_spec.1

theorem perfect_for_generators (ρ : IdealRepresentativeSystem A) (h : GeneratesOnDivisors ρ) :
    IsRepresentativeOddPerfectIdeal ρ linearPlaces I nonzero := by
  refine ⟨proper, ?_, ?_⟩
  · intro J hJ
    exact (no_binary_quotient J hJ.2).elim
  · have hp : ρ.repr P = t := generator_unique (h P (dvd_mul_right P Q))
    have hq : ρ.repr Q = t + 1 := generator_unique (h Q (dvd_mul_left Q P))
    unfold idealRepresentativeDivisorSum
    refine (divisor_sum ρ.repr).trans ?_
    have ht : t + t = 0 := by
      simpa only [map_add, map_zero] using
        congrArg (algebraMap B A) (CharTwo.add_self_eq_zero X)
    rw [ρ.repr_top, hp, hq]
    linear_combination ht + two_zero

/-- A closed counterexample, with a real global function field, its full constants,
its integral closure and the generator condition included in the statement. -/
theorem counterexample :
    FunctionField k K ∧ Module.finrank (RatFunc k) K = 2 ∧
    (∀ z : K, IsAlgebraic k z → ∃ c : k, algebraMap k K c = z) ∧
    IsIntegralClosure A B K ∧ linearPlaces = ∅ ∧
    Prime P ∧ Prime Q ∧ P ≠ Q ∧ Ideal.absNorm P = 4 ∧ Ideal.absNorm Q = 4 ∧
    GeneratesOnDivisors representatives ∧
    IsRepresentativeOddPerfectIdeal representatives linearPlaces I nonzero :=
  ⟨global_function_field, degree_two, full_constants, integers, linearPlaces_empty,
    prime_P, prime_Q, distinct, norm_P, norm_Q, representatives_generate,
    perfect_for_generators representatives representatives_generate⟩

end FormalDerivativeSylvester.BinaryCurve
