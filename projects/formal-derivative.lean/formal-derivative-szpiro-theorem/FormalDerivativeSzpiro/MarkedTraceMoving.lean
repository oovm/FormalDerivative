import FormalDerivativeSzpiro.MarkedTraceModulus

/-! Above a field-dependent depth every fresh contact lies in a moving norm class, simultaneously for all starting points. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

open Filter
variable {K : Type*} [Field K] [NumberField K]

theorem trace_uniform_places (S : Finset (Place K)) :
    ∀ᶠ n : ℕ in atTop, ∀ P ∈ S, ∀ x : K,
      ¬ P.valuation K (x^(2^n : ℕ)+1) < P.valuation K 2 := by
  refine (eventually_all_finset S).mpr fun P _ => ?_
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  filter_upwards [ht.eventually (eventually_gt_atTop
    (Ideal.absNorm P.asIdeal ^ ((ord P 2).toNat+1)))] with n hn x hx
  have he := trace_modulus_norm P hx
  rw [pow_succ] at he
  omega

theorem trace_moving_support (K : Type*) [Field K] [NumberField K] :
    ∀ᶠ n : ℕ in atTop, ∀ (x : K) (P : Place K),
      P.valuation K (x^(2^n : ℕ)+1) < P.valuation K 2 →
      ord P 2 = 0 ∧ 2^(n+1) ≤ Ideal.absNorm P.asIdeal ∧
        2^(n+1) ∣ Ideal.absNorm P.asIdeal - 1 := by
  have h2 : (2:K) ≠ 0 := by norm_num
  filter_upwards [trace_uniform_places (finite_nonunit h2).toFinset] with n hn x P hp
  have he : P.valuation K 2 = 1 := by
    by_contra h
    exact hn P ((finite_nonunit h2).mem_toFinset.mpr h) x hp
  rw [ord_spec P h2, ← WithZero.exp_zero, WithZero.exp_inj] at he
  have ho : ord P 2 = 0 := by omega
  exact ⟨ho, by simpa [ho] using trace_modulus_norm P hp, trace_odd_divides P ho hp⟩

theorem trace_moving_mass (K : Type*) [Field K] [NumberField K] :
    ∀ᶠ n : ℕ in atTop, ∀ (x : K) (S : Finset (Place K)),
      (∀ P ∈ S, Ideal.absNorm P.asIdeal ≤ 2^(n+1) ∨ ¬ 2^(n+1) ∣ Ideal.absNorm P.asIdeal - 1) →
      freshMass S (x^(2^n : ℕ)+1) = freshMass ∅ (x^(2^n : ℕ)+1) := by
  filter_upwards [trace_moving_support K] with n hn x S hS
  refine finsum_congr fun P => ?_
  by_cases h : P ∈ S
  · have hz : freshOrder P (x^(2^n : ℕ)+1) = 0 := by
      by_contra he
      have ht := trace_two_nonneg P
      have hh : ord P 2 < ord P (x^(2^n : ℕ)+1) := by unfold freshOrder at he; omega
      have hx : x^(2^n : ℕ)+1 ≠ 0 := by
        intro ha
        rw [ha,show ord P 0 = 0 by simp [ord]] at hh
        omega
      have hp : P.valuation K (x^(2^n : ℕ)+1) < P.valuation K 2 := by
        rw [ord_spec P hx,ord_spec P (by norm_num : (2:K) ≠ 0),WithZero.exp_lt_exp]
        omega
      obtain ⟨_,hl,hd⟩ := hn x P hp
      have hl' : 1 < 2^(n+1) := one_lt_pow₀ (by decide : (1:ℕ) < 2) (by omega)
      have hu := Nat.le_of_dvd (by omega : 0 < Ideal.absNorm P.asIdeal - 1) hd
      exact (hS P h).elim (fun _ => by omega) (fun hnd => hnd hd)
    simp [h,hz]
  · simp [h]

end FormalDerivative.Szpiro.FieldProfile.Line
