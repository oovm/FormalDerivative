import FormalDerivativeSylvester.EulerSquareCompression

/-!
# Simultaneous square constraints on both blocks of one perfect integer

The incoming factor C and outgoing factor V are fixed before testing the
least square multiple. The same two cross factors occur on opposite sides.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

private theorem square_left {A B : ℕ} (hab : A.Coprime B) (h0 : A*B ≠ 0)
    (hs : IsSquare (A*B)) : IsSquare A := by
  apply Nat.isSquare_iff_even_factorization.mpr
  intro q hq
  by_cases h : q ∣ A
  · have hn : ¬ q ∣ B := fun hd => hq.ne_one (Nat.eq_one_of_dvd_coprimes hab h hd)
    have he := Nat.isSquare_iff_even_factorization.mp hs q hq
    rwa [Nat.factorization_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, add_zero] at he
  · rw [Nat.factorization_eq_zero_of_not_dvd h]
    exact ⟨0,rfl⟩

/-- C is the incoming product, T the internal one, and V the outgoing
product, each with multiplicity. -/
def SquareTest (C T V : ℕ) : Prop :=
  ∃ v d w : ℕ, v^2*d = C ∧ Squarefree d ∧ T = d*w^2 ∧
    sigma 1 (C*d) ≤ V*d ∧ (sigma 1 (C*d) = V*d ↔ T = d)

theorem block_test {C T V A : ℕ} (h0 : A ≠ 0) (hs : IsSquare A)
    (he : C*T = A) (hv : sigma 1 A = V*T) : SquareTest C T V := by
  obtain ⟨v,d,hc,hd⟩ := exists_sq_mul_squarefree C
  subst A
  obtain ⟨⟨w,hw⟩,hle,hiff⟩ := strict_compression h0 hs hc hd hv
  exact ⟨v,d,w,hc,hd,hw,hle,hiff⟩

/-- The two tests apply simultaneously to the actual partition, even
when B is one. No choice of a favorable prime or split is assumed. -/
theorem supplier_compression {p a j M D : ℕ} (hp : p.Prime) (ha : a+1 = 2*j)
    (hD : 2*D = p+1) (hM : M ≠ 0) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) :
    let A := block M (suppliers p M)
    let B := block M (others p M)
    let T := (sigma 1 A).gcd A
    let U := (sigma 1 B).gcd B
    let X := (sigma 1 B).gcd A
    let Z := (sigma 1 A).gcd B
    ∃ H, 2*H = sigma 1 (p^a) ∧ D ∣ H ∧
      SquareTest (H.gcd A * X) T (p^a * Z) ∧ SquareTest (H.gcd B * Z) U X := by
  have hAB := split_blocks p hM
  have hc := disjoint_blocks p M
  have hz : block M (suppliers p M) * block M (others p M) ≠ 0 := by rwa [hAB]
  have hs : IsSquare (block M (suppliers p M) * block M (others p M)) := by rwa [hAB]
  obtain ⟨H,hH,hd,hA,hB,hsa,hsb⟩ := supplier_balance hp ha hD hM hpm hσ
  refine ⟨H,hH,hd,block_test (left_ne_zero_of_mul hz) (square_left hc hz hs) hA ?_,
    block_test (right_ne_zero_of_mul hz)
      (square_left hc.symm (by rwa [mul_comm]) (by rwa [mul_comm])) hB hsb⟩
  rw [mul_assoc]
  exact hsa

end FormalDerivativeSylvester.EulerSupplier
