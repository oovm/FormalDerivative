import FormalDerivativeSzpiro.JProfile
import Mathlib.Data.Nat.Factorization.Basic

/-! A simultaneous integral lift of signed primitive data. -/
namespace FormalDerivative.Szpiro

private theorem factor_part (n : ℕ) (g : ℕ → ℕ) (hg : g 0 = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ p, m.factorization p = g (n.factorization p) := by
  let f := n.factorization.mapRange g hg
  have hs : ∀ p ∈ f.support, Nat.Prime p := by
    intro p hp
    by_contra h
    exact Finsupp.mem_support_iff.mp hp (by
      simp [f, Nat.factorization_eq_zero_of_not_prime n h, hg])
  refine ⟨f.prod (· ^ ·), ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hs p hp).ne_zero
  · intro p
    rw [Nat.factorization_prod_pow_eq_self hs]
    rfl

theorem cube_parts {n : ℕ} (hn : n ≠ 0) :
    ∃ r s x : ℕ, n = r*s^2*x^3 ∧
      (∀ p, r.factorization p = if n.factorization p % 3 = 1 then 1 else 0) ∧
      (∀ p, s.factorization p = if n.factorization p % 3 = 2 then 1 else 0) := by
  obtain ⟨r, hr, hrp⟩ := factor_part n (fun k => if k % 3 = 1 then 1 else 0) rfl
  obtain ⟨s, hs, hsp⟩ := factor_part n (fun k => if k % 3 = 2 then 1 else 0) rfl
  obtain ⟨x, hx, hxp⟩ := factor_part n (fun k => k / 3) rfl
  refine ⟨r,s,x, Nat.eq_of_factorization_eq hn (by positivity) ?_, hrp, hsp⟩
  intro p
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul hr (by positivity), Nat.factorization_pow, Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hrp, hsp, hxp]
  split_ifs <;> omega

theorem square_parts {n : ℕ} (hn : n ≠ 0) :
    ∃ t y : ℕ, n = t*y^2 ∧
      (∀ p, t.factorization p = if n.factorization p % 2 = 1 then 1 else 0) := by
  obtain ⟨t, ht, htp⟩ := factor_part n (fun k => if k % 2 = 1 then 1 else 0) rfl
  obtain ⟨y, hy, hyp⟩ := factor_part n (fun k => k / 2) rfl
  refine ⟨t,y, Nat.eq_of_factorization_eq hn (by positivity) ?_, htp⟩
  intro p
  rw [Nat.factorization_mul ht (by positivity), Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, htp, hyp]
  split_ifs <;> omega

private theorem signed_parts {A B : ℤ} (ha : A ≠ 0) (hb : B ≠ 0) :
    ∃ r s t x y : ℤ, A = r*s^2*x^3 ∧ B = t*y^2 ∧
      (∀ p, r.natAbs.factorization p = if A.natAbs.factorization p % 3 = 1 then 1 else 0) ∧
      (∀ p, s.natAbs.factorization p = if A.natAbs.factorization p % 3 = 2 then 1 else 0) ∧
      (∀ p, t.natAbs.factorization p = if B.natAbs.factorization p % 2 = 1 then 1 else 0) := by
  obtain ⟨r,s,x,h,hr,hs⟩ := cube_parts (Int.natAbs_ne_zero.mpr ha)
  obtain ⟨t,y,k,ht⟩ := square_parts (Int.natAbs_ne_zero.mpr hb)
  refine ⟨if 0 ≤ A then r else -(r : ℤ), s, if 0 ≤ B then t else -(t : ℤ),
    x, y, ?_, ?_, ?_, ?_, ?_⟩
  · have hh : (A.natAbs : ℤ) = (r : ℤ)*s^2*x^3 := by exact_mod_cast h
    rw [Int.natCast_natAbs] at hh
    split
    · rwa [abs_of_nonneg (by assumption)] at hh
    · rw [abs_of_neg (by omega)] at hh
      rw [neg_mul, neg_mul, ← hh, neg_neg]
  · have kk : (B.natAbs : ℤ) = (t : ℤ)*y^2 := by exact_mod_cast k
    rw [Int.natCast_natAbs] at kk
    split
    · rwa [abs_of_nonneg (by assumption)] at kk
    · rw [abs_of_neg (by omega)] at kk
      rw [neg_mul, ← kk, neg_neg]
  · split <;> simpa using hr
  · simpa using hs
  · split <;> simpa using ht

/-- A single curve realizes all prescribed shifts, with no sign restriction
on A, B or C. This is the discriminant of the *equation*, before imposing
local minimality and before removing the fixed factor 12³. -/
theorem simultaneous_lift {A B C : ℤ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (h : A - B = C) :
    ∃ U V M : ℤ, M ≠ 0 ∧ U^3 = A*M ∧ V^2 = B*M ∧ U^3 - V^2 = C*M ∧
      (mordellModel U V).Δ = 12^3*(C*M) ∧
      C * (mordellModel U V).c₄^3 = 1728 * A * (mordellModel U V).Δ ∧
      (∀ p : ℕ, ((C*M).natAbs.factorization p : ℤ) = C.natAbs.factorization p +
        profileShift (A.natAbs.factorization p) (B.natAbs.factorization p)) := by
  obtain ⟨r,s,t,x,y,hA,hB,hr,hs,ht⟩ := signed_parts ha hb
  have hz : r ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 := by
    rw [hA] at ha
    rw [hB] at hb
    simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
      pow_eq_zero_iff (by decide : 3 ≠ 0)] at ha hb
    tauto
  obtain ⟨hr0,hs0,ht0⟩ := hz
  have hm : liftFactor r s t ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 8 hr0) (pow_ne_zero 10 hs0)) (pow_ne_zero 9 ht0)
  have he : r*s^2*x^3 - t*y^2 = C := by rwa [← hA, ← hB]
  obtain ⟨hu,hv,hw,hd⟩ := lift_mordell r s t x y C he
  refine ⟨liftU r s t x, liftV r s t y, liftFactor r s t, hm, hA.symm ▸ hu,
    hB.symm ▸ hv, hw, hd, ?_, ?_⟩
  · rw [hA]
    exact lift_c4_ratio r s t x y C he
  · intro p
    rw [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hc)
      (Int.natAbs_ne_zero.mpr hm), Finsupp.add_apply, Nat.cast_add]
    congr 1
    have hr' := Int.natAbs_ne_zero.mpr hr0
    have hs' := Int.natAbs_ne_zero.mpr hs0
    have ht' := Int.natAbs_ne_zero.mpr ht0
    simp only [liftFactor, Int.natAbs_mul, Int.natAbs_pow]
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, hr, hs, ht, profileShift]
    split_ifs <;> omega

end FormalDerivative.Szpiro
