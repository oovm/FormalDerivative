import FormalDerivativeSylvester.EulerLengthEscape

/-!
# A fourth power in the square and a cube in the Euler half sum

The same prime is retained in the length obstruction and the valuation
split. Only the specified coordinates of the common factor are tested.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem third_square_or_cube {p a M q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : Odd a) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hn : ¬ 3^2 ∣ (sigma 1 M).gcd M)
    (hq : q ∈ M.primeFactors) (hd : q ∣ p+1) :
    ∃ r ∈ M.primeFactors, (r = q ∨ 3 ∣ r-1) ∧ ¬ 3 ∣ M.factorization r+1 ∧
      r^4 ∣ M ∧ (r^2 ∣ (sigma 1 M).gcd M ∨ r^3 ∣ sigma 1 (p^a) / 2) := by
  obtain ⟨r,hr,hs,hl,h4,hr4⟩ := third_escape hp hp4 ha ho hsq hpm hσ hn hq hd
  refine ⟨r,hr,hs,hl,hr4,?_⟩
  apply or_iff_not_imp_left.mpr
  intro hno
  obtain ⟨hrp,_,hM⟩ := Nat.mem_primeFactors.mp hr
  have he := (common_factor hp ha (by omega) hpm hσ).2
  obtain ⟨v,hv⟩ := ha
  obtain ⟨w,hw⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨H,hH,_⟩ := euler_balance hp (show a+1=2*(v+1) by omega)
    (show 2*(w+1)=p+1 by omega) hpm hσ
  rw [← hH, mul_assoc] at he
  have hm := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he
  have h0 : H * (sigma 1 M).gcd M ≠ 0 := by rwa [hm]
  have hH0 := left_ne_zero_of_mul h0
  have hG0 := right_ne_zero_of_mul h0
  have hval := congrArg (fun n : ℕ => n.factorization r) hm
  rw [Nat.factorization_mul hH0 hG0, Finsupp.add_apply] at hval
  rw [hrp.pow_dvd_iff_le_factorization hG0] at hno
  rw [← hH, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    hrp.pow_dvd_iff_le_factorization hH0]
  omega

theorem squarefree_forces_cube {p a M : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : Odd a) (hM : M ≠ 0) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hG : Squarefree ((sigma 1 M).gcd M)) :
    ∃ r ∈ M.primeFactors, (r ∣ p+1 ∨ 3 ∣ r-1) ∧ ¬ 3 ∣ M.factorization r+1 ∧
      r^4 ∣ M ∧ r^3 ∣ sigma 1 (p^a) / 2 := by
  obtain ⟨q,hq,hd,_⟩ := first_plus_source hp hp4 ha hM hpm hσ
  have hn : ∀ u : ℕ, u.Prime → ¬ u^2 ∣ (sigma 1 M).gcd M := by
    intro u hu
    rw [sq]
    exact Nat.squarefree_iff_prime_squarefree.mp hG u hu
  obtain ⟨r,hr,hs,hl,h4,h⟩ := third_square_or_cube hp hp4 ha ho hsq hpm hσ
    (hn 3 Nat.prime_three) hq hd
  exact ⟨r,hr,hs.imp_left (fun he : r = q => by rwa [he]),hl,h4,
    h.resolve_left (hn r (Nat.prime_of_mem_primeFactors hr))⟩

end FormalDerivativeSylvester.EulerSupplier
