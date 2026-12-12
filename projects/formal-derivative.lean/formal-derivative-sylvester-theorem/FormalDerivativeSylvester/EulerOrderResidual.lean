import FormalDerivativeSylvester.EulerOrder
import FormalDerivativeSylvester.EulerIndirect

/-!
# An order obstruction on the same residual divisor sum

Keep the full multiplicity from the Euler half. Unlike the mod-eight
witness, this one can have even order of vanishing, including k = 0.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

/-- The same q is detected by the residue of two and omitted from the
suppliers of the Euler power. Its residual contribution may vanish. -/
theorem order_residual {p a j M t L : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hj : Odd j) (ha : a+1 = 2*j) (hM : M ≠ 0) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hL : p-1 = 2^t*L) (htwo : (2 : ZMod p)^L ≠ 1) :
    ∃ q e R s k : ℕ, q.Prime ∧ q ≠ 2 ∧ M = q^e * R ∧ q.Coprime R ∧
      Even e ∧ 0 < s ∧ e = k+s ∧ s = (p^j+1).factorization q ∧
      k = (sigma 1 R).factorization q ∧ ((q : ZMod p)^s)^L ≠ 1 ∧
      ¬ 2^t ∣ s ∧ ¬ p ∣ sigma 1 (q^e) ∧ numerator R = p^a*q^k ∧
      denominator R = (sigma 1 (p^a) / q^s) * sigma 1 (q^e) := by
  obtain ⟨q,hq,hq2,hd,hbad,hn,hnr⟩ := order_witness hp hp4 hj hL htwo
  obtain ⟨e,R,k,hR,hqr,he,heq,hk,hno,hu,hv⟩ :=
    residual_at_plus hp (by omega) ha hM hsq hpm hσ hq hq2 hd hnr
  exact ⟨q,e,R,_,k,hq,hq2,hR,hqr,he,hq.factorization_pos_of_dvd
    (Nat.succ_ne_zero _) hd,heq,rfl,hk,hbad,hn,hno,hu,hv⟩

end FormalDerivativeSylvester.EulerSupplier
