import FormalDerivativeSylvester.EulerTransfer

/-!
# A transfer attached to the original Euler equation

The first Euler block D divides H = σ(p^a)/2. Either its cube divides
the square and 2 passes the order test, or a non-supplier is forced in D.
In the latter case the reduced transfer must cover all of gcd(H,B).
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

private theorem euler_balance {p a j M D : ℕ} (hp : p.Prime) (ha : a+1 = 2*j)
    (hD : 2*D = p+1) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) :
    ∃ H : ℕ, 2*H = sigma 1 (p^a) ∧ D ∣ H ∧ p.Coprime H ∧
      H * sigma 1 M = p^a * M ∧ H ∣ M := by
  let V := ∑ i ∈ Finset.range j, (p^2)^i
  have hv : sigma 1 (p^a) = (p+1)*V := by
    have hg := geom_sum_mul_add (p-1) (a+1)
    rw [Nat.sub_add_cancel hp.one_lt.le, ← sigma_one_apply_prime_pow hp, ha, pow_mul] at hg
    have hg' := geom_sum_mul_add (p^2-1) j
    have hp1 := hp.one_lt
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)] at hg'
    have hx : (p+1)*(p-1) = p^2-1 := by
      have ht : p-1+1 = p := Nat.sub_add_cancel hp1.le
      have hu : p^2-1+1 = p^2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)
      nlinarith
    apply Nat.eq_of_mul_eq_mul_right (show 0 < p-1 by omega)
    rw [mul_comm (p+1), mul_assoc, hx]
    exact Nat.add_right_cancel (hg.trans hg'.symm)
  let H := D*V
  have hH : 2*H = sigma 1 (p^a) := by rw [hv, ← hD, mul_assoc]
  have hc := Nat.Coprime.of_dvd_right (show H ∣ sigma 1 (p^a) by
    rw [← hH]; exact dvd_mul_left _ _) (sigma_coprime hp)
  rw [isMultiplicative_sigma.map_mul_of_coprime (hpm.pow_left a), ← hH, mul_assoc] at hσ
  have he := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hσ
  exact ⟨H,hH,dvd_mul_right _ _,hc,he,(hc.symm.pow_right a).dvd_of_dvd_mul_left
    (by rw [← he]; exact dvd_mul_right _ _)⟩

private theorem disjoint_blocks (p M : ℕ) :
    (block M (suppliers p M)).Coprime (block M (others p M)) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro q hq
  apply Nat.coprime_prod_right_iff.mpr
  intro r hr
  obtain ⟨hqm,hqs⟩ := Finset.mem_filter.mp hq
  obtain ⟨hrm,hrs⟩ := Finset.mem_filter.mp hr
  have hne : q ≠ r := fun h => hrs (h ▸ hqs)
  exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hqm)
    (Nat.prime_of_mem_primeFactors hrm)).mpr hne).pow_left _).pow_right _

/-- No prior choice of a supplying prime or a positive residual order.
A prime in D forces the non-supplier block to be nonempty. The extracted
two-step path may start at another prime in that block. -/
theorem global_transfer {p a j M D t L : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : a+1 = 2*j) (hD : 2*D = p+1) (hM : M ≠ 0) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hL : p-1 = 2^t*L) :
    let A := block M (suppliers p M)
    let B := block M (others p M)
    (D^3 ∣ M ∧ (2 : ZMod p)^L = 1) ∨
    ∃ u H X Y : ℕ, u ∈ others p M ∧ u ∣ D ∧ 2*H = sigma 1 (p^a) ∧
      X.Coprime Y ∧ 0 < Y ∧ Y < X ∧ sigma 1 B * Y = B * X ∧
      X ∣ A ∧ H*X ∣ A*Y ∧ (X : ZMod p)^L = 1 ∧
      u ∣ H.gcd B ∧ H.gcd B ∣ Y ∧
      ∃ r ∈ others p M, ∃ q ∈ suppliers p M,
        q ∣ X ∧ q ∣ sigma 1 (r ^ M.factorization r) := by
  obtain ⟨H,hH,hDH,hc,hbal,hHM⟩ := euler_balance hp ha hD hpm hσ
  rcases cube_or_indirect hp hp4 hD hM hsq hL with h | ⟨u,hu,_,hno⟩
  · exact Or.inl h
  right
  have hup := Nat.prime_of_mem_primeFactors hu
  have hud := Nat.dvd_of_mem_primeFactors hu
  have huh := dvd_trans hud hDH
  have hum := dvd_trans huh hHM
  have huo : u ∈ others p M := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hup,hum,hM⟩,hno⟩
  have hub : u ∣ block M (others p M) := dvd_trans (dvd_pow_self _
    (hup.factorization_pos_of_dvd hM hum).ne')
    (Finset.dvd_prod_of_mem (fun r => r ^ M.factorization r) huo)
  obtain ⟨X,Y,hxy,hy,hlt,hb,hxa,hdiv,hpow,hpath⟩ :=
    transfer_ratio hp hM hsq hL hc hbal ⟨u,huo⟩
  refine ⟨u,H,X,Y,huo,hud,hH,hxy,hy,hlt,hb,hxa,hdiv,hpow,Nat.dvd_gcd huh hub,?_,hpath⟩
  apply (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right H _) (disjoint_blocks p M).symm).dvd_of_dvd_mul_left
  exact dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans (dvd_mul_right _ _) hdiv)

end FormalDerivativeSylvester.EulerSupplier
