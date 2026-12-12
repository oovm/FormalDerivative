import FormalDerivativeSylvester.EulerThirdSize

/-!
# Three cannot absorb an entire nontrivial residual

For a prime congruent to two modulo three, the length-three block
in a local sum contributes exactly one factor of three and a
nontrivial factor prime to both three and the Euler prime.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

/-- Remove every occurrence of three, including repeated occurrences. -/
noncomputable def awayThree (n : ℕ) : ℕ := n / 3 ^ n.factorization 3

theorem awayThree_dvd (n : ℕ) : awayThree n ∣ n := Nat.ordCompl_dvd n 3

theorem awayThree_mul (n m : ℕ) : awayThree (n*m) = awayThree n * awayThree m :=
  Nat.ordCompl_mul n m 3

theorem awayThree_prod (f : ℕ → ℕ) (s : Finset ℕ) :
    awayThree (∏ q ∈ s, f q) = ∏ q ∈ s, awayThree (f q) := by
  induction s using Finset.induction_on with
  | empty => simp [awayThree]
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq, awayThree_mul, ih]

theorem awayThree_not_dvd {n : ℕ} (hn : n ≠ 0) : ¬ 3 ∣ awayThree n := by
  intro hd
  have h : 3 ^ (n.factorization 3 + 1) ∣ n := by
    rw [pow_succ]
    exact dvd_trans (mul_dvd_mul (dvd_refl _) hd)
      (Nat.ordProj_mul_ordCompl_eq_self n 3).dvd
  rw [Nat.prime_three.pow_dvd_iff_le_factorization hn] at h
  omega

/-- A length-three block contains a factor other than three, regardless
of how many more powers of three the rest of the sum supplies. -/
theorem no_third_power {p q e b k : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (hq : q.Prime) (he : Even e) (hk : 0 < k) :
    sigma 1 (q^e) ≠ p^b * 3^k := by
  intro hx
  have hd : 3 ∣ sigma 1 (q^e) := by
    rw [hx]; exact dvd_mul_of_dvd_right (dvd_pow_self _ hk.ne') _
  obtain ⟨hq3,hl⟩ := three_length hq he hd
  have h := length_block hq hl
  rw [hx, show (∑ i ∈ Finset.range 3, q^i) = q^2+q+1 by
    simp [Finset.sum_range_succ]; ring] at h
  have hd3 := ((third_coprime hp hp3 q).pow_right b).dvd_of_dvd_mul_left h
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd3
  have hn : ¬ 9 ∣ q^2+q+1 := by
    obtain ⟨t,ht⟩ : ∃ t, q = 3*t+1 := ⟨q/3,by omega⟩
    rw [ht,show (3*t+1)^2+(3*t+1)+1 = 9*(t^2+t)+3 by ring]
    omega
  have hi2 : 2 ≤ i := by
    by_contra! hlt
    have hq1 := hq.one_lt
    have hle := Nat.pow_le_pow_right (by decide : 0 < 3) (show i ≤ 1 by omega)
    rw [pow_one, ← hi] at hle
    nlinarith
  exact hn (by rw [hi]; exact pow_dvd_pow 3 hi2)

/-- The only way a residual can vanish after deleting three is for the
original local sum to have been a pure Euler power. -/
theorem stripped_pure {p M q : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (hq : q.Prime) (he : Even (M.factorization q))
    (h : awayThree (residual p M q) = 1) :
    ∃ b : ℕ, sigma 1 (q^M.factorization q) = p^b := by
  have hm : 3 ^ (residual p M q).factorization 3 * awayThree (residual p M q) =
      residual p M q := Nat.ordProj_mul_ordCompl_eq_self _ _
  rw [h,mul_one] at hm
  have hr := (residual_eq p M q).symm
  rw [← hm] at hr
  by_cases hz : (residual p M q).factorization 3 = 0
  · rw [hz,pow_zero,mul_one] at hr
    exact ⟨_,hr⟩
  · exact (no_third_power hp hp3 hq he (Nat.pos_of_ne_zero hz) hr).elim

end FormalDerivativeSylvester.EulerSupplier
