import FormalDerivativeSylvester.EulerGlobalTransfer

/-!
# Exact accounting at two coprime blocks

Each entry is a gcd with the target, so the three entries arriving at a
block need not be coprime. This also covers an empty non-supplier block.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

/-- Extract the part of an entire product in A. The part in B is
coprime to A even when the factors in the product share primes. -/
private theorem incoming {A B P h x y : ℕ} (hAB : A.Coprime B) (hc : P.Coprime A)
    (he : h * x * y = P * (A * B)) :
    h.gcd A * x.gcd A * y.gcd A = A := by
  have hd : ∀ d : ℕ, d ∣ h*x*y → d.gcd A * d.gcd (P*B) = d := by
    intro d hdiv
    apply (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (hc.symm.mul_right hAB)).mpr
    rwa [mul_left_comm A, ← he]
  have hh := hd h (dvd_trans (dvd_mul_right h x) (dvd_mul_right _ y))
  have hx := hd x (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ y))
  have hy := hd y (dvd_mul_left _ _)
  let V := h.gcd A * x.gcd A * y.gcd A
  let W := h.gcd (P*B) * x.gcd (P*B) * y.gcd (P*B)
  have hVW : V * W = A * (P*B) := by
    calc
      _ = (h.gcd A * h.gcd (P*B)) * (x.gcd A * x.gcd (P*B)) *
          (y.gcd A * y.gcd (P*B)) := by unfold V W; ring
      _ = _ := by rw [hh, hx, hy, he, mul_left_comm A]
  have hVA : V.Coprime (P*B) := by
    have hv := hc.symm.mul_right hAB
    exact ((Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right h _) hv).mul_left
      (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right x _) hv)).mul_left
      (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right y _) hv)
  have hWA : W.Coprime A := by
    have hw := hc.mul_left hAB.symm
    exact ((Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right h _) hw).mul_left
      (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right x _) hw)).mul_left
      (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right y _) hw)
  exact Nat.dvd_antisymm (hVA.dvd_of_dvd_mul_right (by rw [← hVW];exact dvd_mul_right _ _))
    (hWA.symm.dvd_of_dvd_mul_right (by rw [hVW];exact dvd_mul_right _ _))

/-- P is the whole distinguished power. The four gcd entries account
for all internal and cross-block factors of the same two divisor sums. -/
theorem exact_balance {A B P H : ℕ} (hab : A.Coprime B) (hp : P.Coprime (A*B))
    (hc : P.Coprime (H * sigma 1 B)) (hp0 : P ≠ 0)
    (he : H * sigma 1 (A*B) = P * (A*B)) :
    let T := (sigma 1 A).gcd A
    let U := (sigma 1 B).gcd B
    let X := (sigma 1 B).gcd A
    let Z := (sigma 1 A).gcd B
    H.gcd A * X * T = A ∧ H.gcd B * Z * U = B ∧
    sigma 1 A = P * (Z*T) ∧ sigma 1 B = X*U := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hab] at he
  have he' : H * sigma 1 B * sigma 1 A = P * (A*B) := by rw [mul_assoc, mul_comm (sigma 1 B), he]
  have hsa : P ∣ sigma 1 A := hc.dvd_of_dvd_mul_left (by rw [he']; exact dvd_mul_right _ _)
  have hsb : sigma 1 B ∣ A*B := hc.symm.coprime_mul_left.dvd_of_dvd_mul_left (by
    rw [← he]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  refine ⟨incoming hab hp.symm.coprime_mul_right.symm he',
    incoming hab.symm hp.symm.coprime_mul_left.symm (by rw [mul_assoc, he, mul_comm B]), ?_,
    ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mpr hsb).symm⟩
  obtain ⟨w, hw⟩ := hsa
  have hd : w ∣ B*A := by
    rw [mul_comm B]
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hp0)
    rw [← hw, ← he']
    exact dvd_mul_left _ _
  rw [hw, hp.symm.coprime_mul_left.symm.gcd_mul_left_cancel,
    hp.symm.coprime_mul_right.symm.gcd_mul_left_cancel,
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab.symm).mpr hd]

/-- The exact identities for the actual supplier partition of a perfect
integer. No order-test failure or nonempty-block hypothesis is needed. -/
theorem supplier_balance {p a j M D : ℕ} (hp : p.Prime) (ha : a+1 = 2*j)
    (hD : 2*D = p+1) (hM : M ≠ 0) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) :
    let A := block M (suppliers p M)
    let B := block M (others p M)
    let T := (sigma 1 A).gcd A
    let U := (sigma 1 B).gcd B
    let X := (sigma 1 B).gcd A
    let Z := (sigma 1 A).gcd B
    ∃ H, 2*H = sigma 1 (p^a) ∧ D ∣ H ∧
      H.gcd A * X * T = A ∧ H.gcd B * Z * U = B ∧
      sigma 1 A = p^a * (Z*T) ∧ sigma 1 B = X*U := by
  obtain ⟨H,he,hd,hc,hbal,_⟩ := euler_balance hp ha hD hpm hσ
  have hcop : p.Coprime (sigma 1 (block M (others p M))) := by
    rw [block_sigma (show others p M ⊆ M.primeFactors from Finset.filter_subset _ _)]
    exact Nat.coprime_prod_right_iff.mpr (fun r hr =>
      hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hr).2)
  exact ⟨H,he,hd,exact_balance (disjoint_blocks p M)
    (by rw [split_blocks p hM]; exact hpm.pow_left a) ((hc.mul_right hcop).pow_left a)
    (pow_ne_zero a hp.ne_zero) (by rw [split_blocks p hM]; exact hbal)⟩

end FormalDerivativeSylvester.EulerSupplier
