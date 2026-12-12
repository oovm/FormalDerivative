import FormalDerivativeRiemann.DedekindPrimePowers

/-!
# 按绝对范数聚合素理想幂的 Mangoldt 权重
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


open Ideal

abbrev PowerIndex := PrimeIdeal K × ℕ

noncomputable def powerNorm (x : PowerIndex K) : ℕ := absNorm (x.1.val ^ (x.2 + 1))

theorem powerNorm_gt_one (x : PowerIndex K) : 1 < powerNorm K x := by
  rw [powerNorm, map_pow]
  exact one_lt_pow₀ (prime_norm_gt_one K x.1) (Nat.succ_ne_zero _)

theorem primePower_injective :
    Function.Injective (fun x : PowerIndex K => x.1.val ^ (x.2+1)) := by
  rintro ⟨P,k⟩ ⟨Q,l⟩ (he : P.val ^ (k+1) = Q.val ^ (l+1))
  have hd : P.val ∣ Q.val ^ (l+1) := he ▸ dvd_pow_self P.val (Nat.succ_ne_zero k)
  have hp : P = Q := Subtype.ext ((prime_dvd_prime_iff_eq P.property Q.property).mp
    (P.property.dvd_of_dvd_pow hd))
  subst Q
  have hn := congrArg (absNorm : Ideal (𝓞 K) → ℕ) he
  rw [map_pow, map_pow] at hn
  obtain rfl := Nat.succ.inj ((pow_right_strictMono₀ (prime_norm_gt_one K P)).injective hn)
  rfl

theorem powerNorm_finite (n : ℕ) : Finite {x : PowerIndex K // powerNorm K x = n} := by
  let _ : Finite {J : Ideal (𝓞 K) // absNorm J = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).to_subtype
  exact Finite.of_injective
    (fun x : {x : PowerIndex K // powerNorm K x = n} =>
      (⟨x.val.1.val ^ (x.val.2+1), x.property⟩ : {J : Ideal (𝓞 K) // absNorm J = n}))
    (fun _ _ he => Subtype.ext (primePower_injective K (congrArg Subtype.val he)))

noncomputable def normMangoldt : ArithmeticFunction ℂ where
  toFun n := ∑' x : {x : PowerIndex K // powerNorm K x = n}, Complex.log (absNorm x.val.1.val)
  map_zero' := by
    have h : IsEmpty {x : PowerIndex K // powerNorm K x = 0} :=
      ⟨fun x => (Nat.ne_of_gt (lt_trans Nat.zero_lt_one (powerNorm_gt_one K x.val))) x.property⟩
    exact tsum_empty

theorem idealTerm_pow (s : ℂ) (J : Ideal (𝓞 K)) (k : ℕ) :
    idealTerm K s (J ^ k) = idealTerm K s J ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, idealTerm_one]
  | succ k ih => rw [pow_succ, idealTerm_mul, ih, pow_succ]

theorem normMangoldt_term (s : ℂ) (n : ℕ) :
    LSeries.term (normMangoldt K) s n =
      ∑' x : {x : PowerIndex K // powerNorm K x = n}, primePowerTerm K s x.val.1 x.val.2 := by
  by_cases hn : n = 0
  · subst n
    rw [LSeries.term_zero]
    have h : IsEmpty {x : PowerIndex K // powerNorm K x = 0} :=
      ⟨fun x => (Nat.ne_of_gt (lt_trans Nat.zero_lt_one (powerNorm_gt_one K x.val))) x.property⟩
    exact tsum_empty.symm
  rw [LSeries.term_of_ne_zero hn]
  change (∑' x : {x : PowerIndex K // powerNorm K x = n}, Complex.log (absNorm x.val.1.val)) /
    (n : ℂ) ^ s = _
  rw [← tsum_div_const]
  refine tsum_congr fun x => ?_
  rw [primePowerTerm, ← idealTerm_pow, idealTerm, show absNorm (x.val.1.val ^ (x.val.2+1)) = n
    from x.property, LSeries.term_of_ne_zero hn, ← mul_div_assoc, mul_one]

theorem normMangoldt_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (normMangoldt K) s (-logDeriv (dedekindZeta K) s) := by
  refine ((primePower_hasSum K hs).tsum_fiberwise (powerNorm K)).congr_fun fun n => ?_
  exact normMangoldt_term K s n

end FormalDerivativeRiemann.Dedekind
