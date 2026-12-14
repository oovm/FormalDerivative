import FormalDerivativeCollatz.ConePreimage

/-! A first failure under dyadic subdivision is a single odd point
between two certified even endpoints. The source interval is arbitrary. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 800000

def IsolatedMiss (k : ℕ) : Prop :=
  HitsOne k ∧ MissesOne (2*k+1) ∧ HitsOne (k+1)

theorem hitsOne_double (k : ℕ) : HitsOne (2*k) ↔ HitsOne k := by
  simpa [ordinary] using hitsOne_iff_iterate (2*k) 1

theorem first_missing_level {a b m : ℕ} (hs : ∀ n, a ≤ n → n ≤ b → HitsOne n)
    (hm : ∃ n, 2^m*a ≤ n ∧ n ≤ 2^m*b ∧ MissesOne n) :
    ∃ j < m, ∃ k, 2^j*a ≤ k ∧ k < 2^j*b ∧ IsolatedMiss k ∧
      ∀ n, 2^j*a ≤ n → n ≤ 2^j*b → HitsOne n := by
  classical
  induction m with
  | zero =>
    obtain ⟨n,h₁,h₂,h₃⟩ := hm
    simp only [pow_zero,one_mul] at h₁ h₂
    exact (h₃ (hs n h₁ h₂)).elim
  | succ m ih =>
    by_cases ht : ∀ n, 2^m*a ≤ n → n ≤ 2^m*b → HitsOne n
    · obtain ⟨n,hl,hu,hn⟩ := hm
      rw [pow_succ',mul_assoc] at hl hu
      have ho : n = 2*(n/2)+1 := by
        by_contra h
        apply hn
        have he : n = 2*(n/2) := by omega
        rw [he,hitsOne_double]
        exact ht _ (by omega) (by omega)
      refine ⟨m,by omega,n/2,by omega,by omega,⟨ht _ (by omega) (by omega),?_,
        ht _ (by omega) (by omega)⟩,ht⟩
      rwa [← ho]
    · push Not at ht
      obtain ⟨j,hj,h⟩ := ih ht
      exact ⟨j,by omega,h⟩

theorem counterexample_inside_dyadic_interval (hf : ¬ IntegerCollatz)
    {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    ∃ k z : ℕ, 2^k*a < z ∧ z < 2^k*b ∧ z%3 ≠ 0 ∧ MissesOne z := by
  change ¬ ∀ n : ℕ, 0 < n → HitsOne n at hf
  push Not at hf
  obtain ⟨n,hn,hm⟩ := hf
  obtain ⟨d,hd⟩ := orbit_unit_target hn
  obtain ⟨k,z,t,hl,hu,hz,he⟩ := unit_inside_dyadic_interval ha hab hd
  refine ⟨k,z,hl,hu,hz,fun h => hm ((hitsOne_iff_iterate n d).mpr ?_)⟩
  rw [← he]
  exact (hitsOne_iff_iterate z t).mp h

theorem isolated_miss_in_every_hit_interval (hf : ¬ IntegerCollatz)
    {a b : ℕ} (ha : 0 < a) (hab : a < b) (hs : ∀ n, a ≤ n → n ≤ b → HitsOne n) :
    ∃ j k : ℕ, 2^j*a ≤ k ∧ k < 2^j*b ∧ IsolatedMiss k ∧
      ∀ n, 2^j*a ≤ n → n ≤ 2^j*b → HitsOne n := by
  obtain ⟨m,z,hl,hu,_,hm⟩ := counterexample_inside_dyadic_interval hf ha hab
  obtain ⟨j,_,h⟩ := first_missing_level (m := m) hs ⟨z,hl.le,hu.le,hm⟩
  exact ⟨j,h⟩

theorem integerCollatz_iff_one_adjacent_pair :
    IntegerCollatz ↔ ∃ a : ℕ, 0 < a ∧ HitsOne a ∧ HitsOne (a+1) ∧
      ∀ j k : ℕ, 2^j*a ≤ k → k < 2^j*(a+1) → HitsOne k → HitsOne (k+1) →
        HitsOne (2*k+1) := by
  constructor
  · intro hc
    exact ⟨1,by decide,hc 1 (by decide),hc 2 (by decide),fun _ _ _ _ _ _ => hc _ (by omega)⟩
  · rintro ⟨a,ha,h₁,h₂,h⟩
    by_contra hf
    have hs : ∀ n, a ≤ n → n ≤ a+1 → HitsOne n := by
      intro n hl hu
      rcases (show n = a ∨ n = a+1 by omega) with rfl|rfl <;> assumption
    obtain ⟨j,k,hl,hu,⟨hk,hm,hk'⟩,_⟩ :=
      isolated_miss_in_every_hit_interval hf ha (by omega : a < a+1) hs
    exact hm (h j k hl hu hk hk')

end FormalDerivativeCollatz
