import FormalDerivativeRiemann.DedekindValuePeriod

/-!
# 用不满一周期的误差修正整数样本，得到逐个模数的单侧下界
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem valueHits_mono (P : ℤ[X]) (p : ℕ) : Monotone (valueHits P p) := by
  intro N M h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

theorem valueHits_bounds (P : ℤ[X]) {p : ℕ} (hp : 0 < p) (N : ℕ) :
    N * residueRootCount P p ≤ p * valueHits P p N + p * residueRootCount P p ∧
    p * valueHits P p N ≤ (N+p) * residueRootCount P p := by
  have ht := (valueHits_mono P p (Nat.mod_lt N hp).le).trans_eq (valueHits_period P hp)
  have he := Nat.div_add_mod N p
  have hl := Nat.mul_le_mul_right (residueRootCount P p) (Nat.mod_lt N hp).le
  have hh := Nat.mul_le_mul_left p ht
  rw [valueHits_split P hp N]
  have hm := congrArg (fun x => x * residueRootCount P p) he
  constructor
  · nlinarith [Nat.zero_le (p * valueHits P p (N % p))]
  · nlinarith [Nat.zero_le (N % p * residueRootCount P p)]

noncomputable def sampleRoots (P : ℤ[X]) (N p : ℕ) : ℝ :=
  (p:ℝ) * valueHits P p N / ((N:ℝ)+p)

theorem sampleRoots_le (P : ℤ[X]) {p : ℕ} (hp : 0 < p) (N : ℕ) :
    sampleRoots P N p ≤ residueRootCount P p := by
  rw [sampleRoots,div_le_iff₀ (by positivity),mul_comm (residueRootCount P p : ℝ)]
  exact_mod_cast (valueHits_bounds P hp N).2

theorem sampleRoots_lower (P : ℤ[X]) {p N D : ℕ} (hp : 0 < p) (hd : 0 < D)
    (hN : 2*D*p ≤ N) :
    (1 - 1/(D:ℝ)) * residueRootCount P p ≤ sampleRoots P N p := by
  have hl : (N:ℝ) * residueRootCount P p ≤
      (p:ℝ) * valueHits P p N + p * (residueRootCount P p : ℝ) := by
    exact_mod_cast (valueHits_bounds P hp N).1
  have hs : 2*(D:ℝ)*p ≤ (N:ℝ) := by exact_mod_cast hN
  have hh : 2*(p:ℝ) ≤ ((N:ℝ)+p)/D := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) p]
  rw [sampleRoots,le_div_iff₀ (by positivity)]
  have hv := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) (residueRootCount P p))
  simp only [div_eq_mul_inv] at hv ⊢
  nlinarith only [hl,hv]

end FormalDerivativeRiemann.Dedekind
