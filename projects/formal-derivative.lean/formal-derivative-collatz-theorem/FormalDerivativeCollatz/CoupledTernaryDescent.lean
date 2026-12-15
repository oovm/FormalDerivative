import FormalDerivativeCollatz.CoupledTernaryReadout

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Spend a fraction of the original clock at each descent. Only
    starts inside the original observation window are used. -/
theorem ternary_descent_chain (H : ℕ → ℝ) (M A B r : ℝ)
    (hn : ∀ i, 0 ≤ H i) (hb : 0 < B)
    (hc : A + B*r ≤ B)
    (hs : ∀ i : ℕ, i + B * H i ≤ B * H 0 → M < H i →
      ∃ j : ℕ, i < j ∧ (j:ℝ) ≤ i + A * H i ∧ H j ≤ r * H i) :
    ∃ i : ℕ, (i:ℝ) ≤ B * H 0 ∧ H i ≤ M := by
  obtain ⟨N,hN⟩ := exists_nat_gt (B * H 0)
  have aux (k : ℕ) : ∀ i : ℕ, N ≤ i+k → (i:ℝ) + B * H i ≤ B * H 0 →
      ∃ j : ℕ, (j:ℝ) ≤ B * H 0 ∧ H j ≤ M := by
    induction k with
    | zero =>
      intro i hi he
      have hi' : (N:ℝ) ≤ i := by exact_mod_cast (show N ≤ i by omega)
      have : 0 ≤ B * H i := mul_nonneg hb.le (hn i)
      linarith
    | succ k ih =>
      intro i hi he
      by_cases h : H i ≤ M
      · exact ⟨i,by linarith [mul_nonneg hb.le (hn i)],h⟩
      obtain ⟨j,hij,hj,h'⟩ := hs i he (lt_of_not_ge h)
      apply ih j (by omega)
      linarith only [he,hj,mul_le_mul_of_nonneg_left h' hb.le,
        mul_le_mul_of_nonneg_right hc (hn i)]
  exact aux N 0 (by omega) (by simp)

/-- A lower bound on every late geometric block gives a lower bound
    for the full mistake count, even for a machine chosen afterwards. -/
theorem ternary_geometric_mistakes (C : ℕ → ℕ) (hC : Monotone C)
    {a m R N : ℕ} (hm : a ≤ m) (hn : 4^m ≤ N)
    (hb : ∀ i, a ≤ i → i < m → C (4^i) + R ≤ C (4^(i+1))) :
    C (4^a) + (m-a)*R ≤ C N := by
  apply le_trans _ (hC hn)
  clear hn
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have h := ih (fun j hj hj' => hb j hj (by omega))
    have he := hb i hi (by omega)
    rw [show i+1-a = i-a+1 by omega, Nat.add_mul, one_mul]
    omega

/-- An all-odd prefix attains the leading coefficient one: after j
    steps the value plus one is exactly the displayed product. -/
theorem ternary_odd_sharp {m j : ℕ} (hj : j ≤ m) :
    shortcut^[j] (2^m-1) + 1 = 3^j * 2^(m-j) ∧
    (j < m → shortcut^[j] (2^m-1) % 2 = 1) := by
  have aux (t : ℕ) (ht : t ≤ m) : shortcut^[t] (2^m-1) + 1 = 3^t * 2^(m-t) := by
    induction t with
    | zero =>
      have hp : 0 < (2:ℕ)^m := by positivity
      simp [Nat.sub_add_cancel hp]
    | succ t ih =>
      have he := ih (by omega)
      rw [show m-t = m-(t+1)+1 by omega,pow_succ 2 (m-(t+1)),← mul_assoc] at he
      have ho : shortcut^[t] (2^m-1) % 2 = 1 := by omega
      rw [iterate_succ_apply',pow_succ 3, mul_right_comm]
      have hh := twice_shortcut (shortcut^[t] (2^m-1))
      rw [ho,pow_one] at hh
      omega
  refine ⟨aux j hj, ?_⟩
  intro hl
  have he := aux j hj
  rw [show m-j = m-(j+1)+1 by omega,pow_succ 2 (m-(j+1)),← mul_assoc] at he
  omega

end FormalDerivativeCollatz.Coupling
