import FormalDerivativeSzpiro.MarkedJetPair

/-! A fixed-degree system at unbounded primes obeys the characteristic
zero Wronskian bound, including the case of a flat quotient. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField
open scoped Classical

variable {K J : Type*} [Field K]

theorem jet_ratio_contact {P Q : K[X]} {x y z : K} {m : ℕ} (hx : x ≠ 0)
    (h : ∀ k < m, x * eval z (hasseDeriv k P) = y * eval z (hasseDeriv k Q)) :
    (X - C z)^m ∣ P - C (y/x) * Q := by
  rw [X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]
  intro k hk
  rw [taylor_coeff, map_sub, ← smul_eq_C_mul, map_smul, eval_sub, eval_smul,
    smul_eq_mul, sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hx, mul_comm]
  exact h k hk

variable [NumberField K] [Fintype J]

theorem jet_matching_budget {d : ℕ} {z x y : J → 𝓞 K} {m : J → ℕ} {t : J}
    (hz : Function.Injective z) (hx : ∀ j, (x j : K) ≠ 0)
    (hr : Function.Injective (fun j => (y j : K) / (x j : K))) (ht : 0 < m t)
    (h : ∀ n : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p),
      n < p ∧ pairJets red d z x y m t) :
    (∑ j, (m j - 1)) < 2*d ∨ (∑ j, if j = t then 0 else m j) ≤ d := by
  obtain ⟨P,Q,hP,hQ,he,hn⟩ := pair_jet_lift h
  have hb : eval (z t : K) Q ≠ 0 := by
    have h0 := hn 0 ht
    rw [hasseDeriv_zero', ite_eq_left rfl] at h0
    exact right_ne_zero_of_mul (h0.trans_ne one_ne_zero)
  have hz' : Function.Injective (fun j => (z j : K)) :=
    (IsFractionRing.injective (𝓞 K) K).comp hz
  rcases matching_budget (A := P) (B := Q) hz' hr
      (fun j => jet_ratio_contact (hx j) (he j)) t ht hb with hl|hl
  · left
    rw [two_mul]
    exact hl.trans_le (Nat.add_le_add hP hQ)
  · exact Or.inr (hl.trans hQ)

end FormalDerivative.Szpiro.FieldProfile.Line
