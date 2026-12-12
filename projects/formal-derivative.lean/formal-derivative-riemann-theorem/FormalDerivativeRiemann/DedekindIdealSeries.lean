import FormalDerivativeRiemann.DedekindNormDerivative

/-!
# 按全部理想展开数域 ζ，保留同范数的重数
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


open Ideal

/-- 零理想贡献零，从而可以在整个理想幺半群上求和。 -/
noncomputable def idealTerm (s : ℂ) (J : Ideal (𝓞 K)) : ℂ :=
  LSeries.term (fun _ => 1) s (absNorm J)

theorem idealTerm_zero (s : ℂ) : idealTerm K s 0 = 0 := by
  simp [idealTerm]

theorem idealTerm_one (s : ℂ) : idealTerm K s 1 = 1 := by
  simp [idealTerm, LSeries.term_of_ne_zero]

theorem idealTerm_mul (s : ℂ) (A B : Ideal (𝓞 K)) :
    idealTerm K s (A*B) = idealTerm K s A * idealTerm K s B := by
  by_cases ha : absNorm A = 0
  · simp [idealTerm, map_mul, ha]
  by_cases hb : absNorm B = 0
  · simp [idealTerm, map_mul, hb]
  have hp := Complex.mul_cpow_ofReal_nonneg
    (Nat.cast_nonneg (absNorm A)) (Nat.cast_nonneg (absNorm B)) s
  simp only [Complex.ofReal_natCast] at hp
  simp only [idealTerm, map_mul, LSeries.term_of_ne_zero (mul_ne_zero ha hb),
    LSeries.term_of_ne_zero ha, LSeries.term_of_ne_zero hb, Nat.cast_mul, hp, div_mul_div_comm,
    one_mul]

theorem normCount_term_eq (s : ℂ) (n : ℕ) :
    LSeries.term (normCount K) s n =
      Nat.card {J : Ideal (𝓞 K) // absNorm J = n} • LSeries.term (fun _ => 1) s n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn, normCount_apply K hn, LSeries.term_of_ne_zero hn,
    nsmul_eq_mul, ← mul_div_assoc, mul_one]

theorem idealTerm_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (idealTerm K s) := by
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  rw [← summable_norm_iff, ← e.summable_iff]
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
  constructor
  · intro n
    let _ : Finite {J : Ideal (𝓞 K) // absNorm J = n} :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).to_subtype
    let _ := Fintype.ofFinite {J : Ideal (𝓞 K) // absNorm J = n}
    exact (hasSum_fintype _).summable
  · have h : Summable (LSeries.term (normCount K) s) := (normCount_summable_iff K).2 hs
    refine h.norm.congr fun n => ?_
    change ‖LSeries.term (normCount K) s n‖ =
      ∑' J : {J : Ideal (𝓞 K) // absNorm J = n}, ‖idealTerm K s J.val‖
    simp only [idealTerm, show ∀ J : {J : Ideal (𝓞 K) // absNorm J = n},
        absNorm J.val = n from fun J => J.property, tsum_const, normCount_term_eq, nsmul_eq_mul,
      norm_mul, Complex.norm_natCast]

theorem dedekindZeta_eq_tsum_ideal {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = ∑' J, idealTerm K s J := by
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  have h := e.summable_iff.mpr (idealTerm_summable K hs)
  rw [← normCount_LSeries, LSeries, ← e.tsum_eq (idealTerm K s)]
  refine Eq.trans ?_ h.tsum_sigma.symm
  refine tsum_congr fun n => ?_
  change LSeries.term (normCount K) s n =
    ∑' J : {J : Ideal (𝓞 K) // absNorm J = n}, idealTerm K s J.val
  simp only [idealTerm, show ∀ J : {J : Ideal (𝓞 K) // absNorm J = n},
        absNorm J.val = n from fun J => J.property, tsum_const, normCount_term_eq]

end FormalDerivativeRiemann.Dedekind
