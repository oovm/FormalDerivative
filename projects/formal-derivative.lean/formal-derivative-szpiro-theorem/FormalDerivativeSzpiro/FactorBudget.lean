import FormalDerivativeSzpiro.Seventh

/-! Exact multiplicative form of the prime excess at slope six. -/
namespace FormalDerivative.Szpiro
open scoped Classical

private noncomputable def primeLog (n : ℕ) (p : Subtype Nat.Prime) : ℝ :=
  (n.factorization p : ℝ) * Real.log (p : ℕ)

private theorem primeLog_support (n : ℕ) :
    Function.support (primeLog n) ⊆ (↑(n.primeFactors.subtype Nat.Prime) : Set (Subtype Nat.Prime)) := by
  intro p hp
  change (p : Subtype Nat.Prime) ∈ n.primeFactors.subtype Nat.Prime
  rw [Finset.mem_subtype, ← Nat.support_factorization, Finsupp.mem_support_iff]
  exact fun h => hp (by simp [primeLog, h])

private theorem sum_primeLog {n : ℕ} (h : n ≠ 0) :
    ∑ᶠ p, primeLog n p = Real.log n := by
  rw [finsum_eq_sum_of_support_subset _ (primeLog_support n)]
  unfold primeLog
  rw [Finset.sum_subtype_of_mem (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
  have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization h
  rw [hprod, Real.log_prod (fun p hp => pow_ne_zero _ (by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  simp only [Real.log_pow]

theorem absRad_pos (D : ℤ) : 0 < absRad D :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem absRad_order (D : ℤ) (p : ℕ) :
    (absRad D).factorization p = if D.natAbs.factorization p = 0 then 0 else 1 := by
  rw [absRad, Nat.factorization_prod_apply (fun q hq =>
    (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  have hp : p ∈ D.natAbs.primeFactors ↔ D.natAbs.factorization p ≠ 0 := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  rw [Finset.sum_congr (s₂ := D.natAbs.primeFactors) (g := fun q => if p = q then 1 else 0)
    rfl (fun q hq => by rw [(Nat.prime_of_mem_primeFactors hq).factorization,
      Finsupp.single_apply]; simp [eq_comm])]
  simp [hp]

namespace PrimitiveDifference

structure Parts (T : PrimitiveDifference) where
  r : ℕ
  s : ℕ
  t : ℕ
  x : ℕ
  y : ℕ
  left : T.A.natAbs = r*s^2*x^3
  right : T.B.natAbs = t*y^2
  ordR : ∀ p, r.factorization p = if T.A.natAbs.factorization p % 3 = 1 then 1 else 0
  ordS : ∀ p, s.factorization p = if T.A.natAbs.factorization p % 3 = 2 then 1 else 0
  ordT : ∀ p, t.factorization p = if T.B.natAbs.factorization p % 2 = 1 then 1 else 0

theorem parts_exist (T : PrimitiveDifference) : Nonempty T.Parts := by
  obtain ⟨r,s,x,he,hr,hs⟩ := cube_parts (Int.natAbs_ne_zero.mpr T.ha)
  obtain ⟨t,y,hf,ht⟩ := square_parts (Int.natAbs_ne_zero.mpr T.hb)
  exact ⟨⟨r,s,t,x,y,he,hf,hr,hs,ht⟩⟩

namespace Parts
variable {T : PrimitiveDifference} (P : T.Parts)

def budget : ℕ := absRad T.C ^ 6 * P.r^4 * P.s^2 * P.t^3

theorem positive : 0 < P.r ∧ 0 < P.s ∧ 0 < P.t ∧ 0 < P.x ∧ 0 < P.y := by
  have ha := Int.natAbs_ne_zero.mpr T.ha
  have hb := Int.natAbs_ne_zero.mpr T.hb
  rw [P.left] at ha
  rw [P.right] at hb
  simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff (by decide : 3 ≠ 0),
    pow_eq_zero_iff (by decide : 2 ≠ 0), not_or] at ha hb
  omega

theorem budget_pos : 0 < P.budget := by
  obtain ⟨hr,hs,ht,_,_⟩ := P.positive
  have := absRad_pos T.C
  unfold budget
  positivity

theorem budget_order (p : Nat.Primes) :
    (P.budget.factorization p : ℤ) = intOrder p T.C - T.disc p + 6 * T.charge p := by
  obtain ⟨hr,hs,ht,_,_⟩ := P.positive
  have := absRad_pos T.C
  unfold budget
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul, absRad_order, P.ordR, P.ordS, P.ordT, disc, charge, intOrder,
    profileCharge, profileShift]
  split_ifs <;> omega

theorem excess_six :
    T.excess 6 = Real.log T.C.natAbs - Real.log P.budget := by
  have h (n : ℕ) : Function.HasFiniteSupport (primeLog n) :=
    (n.primeFactors.subtype Nat.Prime).finite_toSet.subset (primeLog_support n)
  rw [← sum_primeLog (Int.natAbs_ne_zero.mpr T.hc), ← sum_primeLog P.budget_pos.ne',
    ← finsum_sub_distrib (h _) (h _)]
  change (∑ᶠ p : Subtype Nat.Prime, T.term 6 p) = _
  congr 1
  funext p
  have hp : (P.budget.factorization p : ℝ) =
      T.C.natAbs.factorization p - (T.disc p : ℝ) + 6 * T.charge p := by
    exact_mod_cast P.budget_order p
  unfold term primeLog
  rw [hp]
  ring

theorem six_iff : T.excess 6 ≤ 0 ↔ T.C.natAbs ≤ P.budget := by
  rw [P.excess_six, sub_nonpos, Real.log_le_log_iff
    (by exact_mod_cast Int.natAbs_pos.mpr T.hc) (by exact_mod_cast P.budget_pos)]
  exact_mod_cast Iff.rfl

end Parts

theorem pure_excess (T : PrimitiveDifference) {u v : ℤ}
    (ha : T.A = u^3) (hb : T.B = v^2) (L : ℝ) :
    T.excess L = Real.log T.C.natAbs - L * Real.log (absRad T.C) := by
  have h (n : ℕ) : Function.HasFiniteSupport (primeLog n) :=
    (n.primeFactors.subtype Nat.Prime).finite_toSet.subset (primeLog_support n)
  have hm : Function.HasFiniteSupport (fun p => L * primeLog (absRad T.C) p) :=
    (h (absRad T.C)).subset fun p hp h0 => hp (by simp [show primeLog _ p = 0 from h0])
  rw [← sum_primeLog (Int.natAbs_ne_zero.mpr T.hc), ← sum_primeLog (absRad_pos T.C).ne',
    mul_finsum, ← finsum_sub_distrib (h _) hm]
  change (∑ᶠ p : Subtype Nat.Prime, T.term L p) = _
  congr 1
  funext p
  have h₁ : intOrder p T.A % 3 = 0 := by
    simp [intOrder, ha, Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply,
      smul_eq_mul]
  have h₂ : intOrder p T.B % 2 = 0 := by
    simp [intOrder, hb, Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply,
      smul_eq_mul]
  simp only [term, disc, charge, profileShift, profileCharge, h₁, h₂]
  by_cases hc : T.C.natAbs.factorization p = 0
  · simp [primeLog, absRad_order, intOrder, hc]
  · simp [primeLog, absRad_order, intOrder, hc]
    ring

theorem excess_antitone (T : PrimitiveDifference) : Antitone T.excess := by
  intro L M h
  apply finsum_le_finsum (T.term_finite M) (T.term_finite L)
  intro p
  have hp : (0 : ℝ) ≤ T.charge p := by
    exact_mod_cast (show 0 ≤ T.charge p by unfold charge profileCharge; split_ifs <;> omega)
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_right h hp) _)
    (log_prime_nonneg p)

end PrimitiveDifference
end FormalDerivative.Szpiro
