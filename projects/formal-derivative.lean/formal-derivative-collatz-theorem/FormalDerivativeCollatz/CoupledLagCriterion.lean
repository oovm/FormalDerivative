import FormalDerivativeCollatz.CoupledLagFull
import FormalDerivativeCollatz.IntegerCriterion

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Two distinct lags, with no common starting time or truncation required. -/
def FactorialPrefixes (x : ℕ → ℕ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, PrefixLag x (Nat.factorial n) ∧ PrefixLag x (Nat.factorial n + 1)

variable {x a : ℕ → ℕ}

theorem lag_prefix_unit {r : ℕ} (hx : 1 < x 0) (he : ∀ i ≥ r, x i = 1)
    {d : ℕ} (hd : r ≤ d) : PrefixLag x d := by
  obtain ⟨k,hk,hk'⟩ : ∃ k : ℕ, 0 < k ∧ x 0 / 2^k = 1 := by
    refine ⟨Nat.log 2 (x 0), Nat.log_pos (by decide) hx,?_⟩
    have hh := Nat.pow_log_le_self 2 (show x 0 ≠ 0 by omega)
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x 0)
    rw [pow_succ] at ht
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm]
      exact ht
    rw [Nat.le_div_iff_mul_le (by positivity),one_mul]
    exact hh
  exact ⟨0,k,hk,by rw [zero_add,hk',he d hd]⟩

theorem lag_prefix_no_cycle (c : PrimitiveCycle) {n : ℕ} (hn : c.r ≤ n) :
    ¬ PrefixLag c.x (Nat.factorial n) := by
  obtain ⟨q,hq⟩ := Nat.dvd_factorial c.pos hn
  have ht (j : ℕ) : c.x (c.r*j) = c.x 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,add_comm]
      exact (odd_repeat_shift c.step c.odd c.back (c.r*j)).trans (by simpa using ih)
  rintro ⟨i,k,hk,hv⟩
  have hp : 0 < c.x (i+Nat.factorial n) := by
    have := Nat.odd_iff.mp (c.odd (i+Nat.factorial n))
    omega
  have he : c.x (i+Nat.factorial n) = c.x i := by
    rw [hq,add_comm]
    simpa using odd_repeat_shift c.step c.odd (ht q) i
  exact (lag_prefix_smaller hp hk hv).ne he

theorem lag_prefix_repeat (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hf : FactorialPrefixes x) : ¬ Injective x := by
  intro hi
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lag_prefix_spacing h ho hi (show 0 < 1 by decide))
  obtain ⟨n,hn,ha,hb⟩ := hf N
  exact hN (Nat.factorial n) (hn.trans (Nat.self_le_factorial n)) ⟨ha,hb⟩

/-- A criterion only: the universal prefix assertion remains open. -/
theorem integerCollatz_iff_factorial_prefixes :
    IntegerCollatz ↔ ∀ x a : ℕ → ℕ, (∀ i, 2^a i*x (i+1) = 3*x i+1) →
      (∀ i, Odd (x i)) → 1 < x 0 → FactorialPrefixes x := by
  rw [integerCollatz_iff_odd]
  constructor
  · intro hall x a h ho hx N
    obtain ⟨r,hr⟩ := hall x a h ho
    have he (i : ℕ) (hi : r ≤ i) : x i = 1 := by
      simpa only [Nat.add_sub_of_le hi] using odd_hit_persists h ho hr (i-r)
    have hu := Nat.self_le_factorial (N+r)
    exact ⟨N+r,by omega,lag_prefix_unit hx he (by omega),lag_prefix_unit hx he (by omega)⟩
  intro hall x a h ho
  by_cases hx : 1 < x 0
  · have hn := lag_prefix_repeat h ho (hall x a h ho hx)
    obtain ⟨c,i,hc,_⟩ := primitive_cycle_of_repeat h ho hn
    have h₁ : c.x 0 = 1 := by
      by_contra he
      have hp := Nat.odd_iff.mp (c.odd 0)
      obtain ⟨n,hn,ha,_⟩ := hall c.x c.a c.step c.odd (by omega) c.r
      exact lag_prefix_no_cycle c hn ha
    exact ⟨i,by simpa [hc] using h₁⟩
  have := Nat.odd_iff.mp (ho 0)
  exact ⟨0,by omega⟩

end FormalDerivativeCollatz.Coupling
