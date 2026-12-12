import FormalDerivativeRiemann.DedekindPrimeOnly
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.NumberTheory.Chebyshev

/-!
# 同一个有理素数上方的对数权重预算
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Ideal Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def rationalBase (P : PrimeIdeal K) : ℕ := absNorm (P.val.under ℤ)

theorem rationalBase_prime (P : PrimeIdeal K) : Nat.Prime (rationalBase P) := by
  have : P.val.IsPrime := isPrime_of_prime P.property
  have : NeZero P.val := ⟨P.property.ne_zero⟩
  exact Nat.absNorm_under_prime P.val

theorem rationalBase_pow (P : PrimeIdeal K) :
    rationalBase P ^ P.val.inertiaDeg ℤ = absNorm P.val := by
  have : P.val.IsPrime := isPrime_of_prime P.property
  unfold rationalBase
  exact Ideal.pow_inertiaDeg _ P.val

theorem rationalBase_small (P : PrimeIdeal K) {n : ℕ} (hn : absNorm P.val ≤ n)
    (hf : P.val.inertiaDeg ℤ ≠ 1) :
    rationalBase P ∈ Nat.primesLE ⌊Real.sqrt (n : ℝ)⌋₊ := by
  have hp := rationalBase_prime P
  have : P.val.IsPrime := isPrime_of_prime P.property
  have hpos := P.val.inertiaDeg_pos ℤ
  have hsq := (Nat.pow_le_pow_right hp.pos (show 2 ≤ P.val.inertiaDeg ℤ by omega)).trans
    ((rationalBase_pow P).le.trans hn)
  rw [Nat.mem_primesLE, Nat.le_floor_iff (Real.sqrt_nonneg _)]
  exact ⟨Real.le_sqrt_of_sq_le (by exact_mod_cast hsq), hp⟩

theorem degree_mass_le (S : Finset (PrimeIdeal K)) {p : ℕ} (hp : p.Prime)
    (h : ∀ P ∈ S, rationalBase P = p) :
    ∑ P ∈ S, P.val.inertiaDeg ℤ ≤ Module.finrank ℚ K := by
  let _ : Fact p.Prime := ⟨hp⟩
  let I := Ideal.span {(p : ℤ)}
  have hI : I.IsPrime := inferInstance
  let _ := Fintype.ofFinite (I.primesOver (𝓞 K))
  let e : S → I.primesOver (𝓞 K) := fun P =>
    ⟨P.val.val, isPrime_of_prime P.val.property, by
      unfold I
      rw [← h P.val P.property]
      exact Int.liesOver_span_absNorm _⟩
  have hi : Function.Injective e := fun _ _ he =>
    Subtype.ext (Subtype.ext (congrArg (fun q : I.primesOver (𝓞 K) => q.val) he))
  rw [← RingOfIntegers.rank K, ← Ideal.sum_ramification_inertia_eq_finrank I (𝓞 K),
    ← Finset.sum_attach]
  let g (q : I.primesOver (𝓞 K)) := q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ
  calc
    _ ≤ ∑ P ∈ S.attach, g (e P) := by
      refine sum_le_sum fun P _ => ?_
      exact Nat.le_mul_of_pos_left _ ((e P).val.ramificationIdx_pos ℤ)
    _ = ∑ q ∈ S.attach.image e, g q := (sum_image hi.injOn).symm
    _ ≤ ∑ q : I.primesOver (𝓞 K), g q :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem local_log_mass_le (S : Finset (PrimeIdeal K)) {p : ℕ} (hp : p.Prime)
    (h : ∀ P ∈ S, rationalBase P = p) :
    ∑ P ∈ S, Real.log (absNorm P.val) ≤ (Module.finrank ℚ K : ℝ) * Real.log p := by
  calc
    _ = (↑(∑ P ∈ S, P.val.inertiaDeg ℤ) : ℝ) * Real.log p := by
      rw [Nat.cast_sum, sum_mul]
      refine sum_congr rfl fun P hP => ?_
      rw [← rationalBase_pow P, h P hP, Nat.cast_pow, Real.log_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degree_mass_le S hp h))
      (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))

end FormalDerivativeRiemann.Dedekind
