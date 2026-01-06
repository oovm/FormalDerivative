import FormalDerivativeSchanuel.Positive.CarlitzModulePolyTop

/-!
# `θ` 在 `F₂` 上超越（25 号 · 第 3 步·二元实例，q = 2）

用底项（最低 `u`-幂）演算证明：非零多项式 `P ∈ F₂[X]` 满足
`aeval θ P ≠ 0`。证明：`θ = u^{−1}`，故 `θ^n = u^{−n}`；`aeval θ P` 的
最低 `u`-幂为 `u^{−deg P}` 且系数 `1`（特征 2 下首项系数为 1），不可能为零。

这给出 `Transcendental (ZMod 2) thetaInf`，从而可用
`RatFunc.algEquivOfTranscendental` 把 `k = F₂(θ)` 识别为 `RatFunc F₂`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Polynomial HahnSeries

/-- 支撑下界：`x` 在 `u^k`（`k < N`）处系数为零。 -/
def HasSupportGe (x : KInf) (N : ℤ) : Prop := ∀ k : ℤ, k < N → x.coeff k = 0

/-- 底项：支撑下界为 `N`，且 `u^N` 处系数为 `1`。 -/
def HasBottomTerm (x : KInf) (N : ℤ) : Prop := HasSupportGe x N ∧ x.coeff N = 1

theorem hasSupportGe_zero (N : ℤ) : HasSupportGe (0 : KInf) N := by
  intro k _
  simp

theorem HasSupportGe.mono {x : KInf} {M N : ℤ} (h : HasSupportGe x M) (hNM : N ≤ M) :
    HasSupportGe x N :=
  fun k hk => h k (lt_of_lt_of_le hk hNM)

/-! ## `θ^n` 的底项 -/

/-- `θ^n = u^{−n}`（单项）。 -/
theorem thetaInf_pow_eq_single (n : ℕ) :
    thetaInf ^ n = HahnSeries.single (-(n : ℤ)) (1 : ZMod 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, thetaInf_eq_single, HahnSeries.single_mul_single]
      congr 1
      push_cast
      ring

/-- `θ^n` 的底项为 `u^{−n}`。 -/
theorem hasBottomTerm_theta_pow (n : ℕ) :
    HasBottomTerm (thetaInf ^ n) (-(n : ℤ)) := by
  constructor
  · intro k hk
    rw [thetaInf_pow_eq_single, HahnSeries.coeff_single_of_ne (by omega)]
  · rw [thetaInf_pow_eq_single, HahnSeries.coeff_single_same]

/-! ## 乘法与加法 -/

theorem HasSupportGe.mul {x y : KInf} {M N : ℤ}
    (hx : HasSupportGe x M) (hy : HasSupportGe y N) :
    HasSupportGe (x * y) (M + N) := by
  intro k hk
  by_contra hk0
  have hmem : k ∈ (x * y).support := (HahnSeries.mem_support _ _).mpr hk0
  have hsub := HahnSeries.support_mul_subset (x := x) (y := y) hmem
  rw [Set.mem_add] at hsub
  obtain ⟨i, hi, j, hj, hij⟩ := hsub
  have hiM : M ≤ i := by
    by_contra h
    exact (HahnSeries.mem_support x i).mp hi (hx i (lt_of_not_ge h))
  have hjN : N ≤ j := by
    by_contra h
    exact (HahnSeries.mem_support y j).mp hj (hy j (lt_of_not_ge h))
  omega

theorem HasBottomTerm.mul {x y : KInf} {M N : ℤ}
    (hx : HasBottomTerm x M) (hy : HasBottomTerm y N) :
    HasBottomTerm (x * y) (M + N) := by
  refine ⟨hx.1.mul hy.1, ?_⟩
  rw [HahnSeries.coeff_mul]
  have hsingle : ∀ ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support (M + N),
      x.coeff ij.1 * y.coeff ij.2 = if ij = (M, N) then 1 else 0 := by
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij
    obtain ⟨hi, hj, hsum⟩ := hij
    by_cases hiM : i = M
    · subst hiM
      have hjN : j = N := by omega
      subst hjN
      rw [hx.2, hy.2, one_mul]
      simp
    · have hlt : M < i := by
        have hle : M ≤ i := by
          by_contra h
          exact (HahnSeries.mem_support x i).mp hi (hx.1 i (lt_of_not_ge h))
        omega
      have hjN : j < N := by omega
      rw [hy.1 j hjN, mul_zero]
      simp [hiM]
  have hmem : (M, N) ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support (M + N) := by
    rw [Finset.mem_antidiagonal]
    exact ⟨(HahnSeries.mem_support x M).mpr (by rw [hx.2]; norm_num),
      (HahnSeries.mem_support y N).mpr (by rw [hy.2]; norm_num), rfl⟩
  rw [Finset.sum_congr rfl hsingle, Finset.sum_eq_single (M, N)]
  · simp
  · intro ij _ hne
    simp [hne]
  · intro hnotin
    exact absurd hmem hnotin

theorem HasSupportGe.add {x y : KInf} {M N : ℤ}
    (hx : HasSupportGe x M) (hy : HasSupportGe y N) (hMN : M ≤ N) :
    HasSupportGe (x + y) M := by
  intro k hk
  rw [HahnSeries.coeff_add, hx k hk]
  rw [hy k (lt_of_lt_of_le hk hMN), add_zero]

theorem HasBottomTerm.add {x y : KInf} {M N : ℤ}
    (hx : HasBottomTerm x M) (hy : HasSupportGe y N) (hMN : M < N) :
    HasBottomTerm (x + y) M := by
  refine ⟨hx.1.add hy (le_of_lt hMN), ?_⟩
  rw [HahnSeries.coeff_add, hy M hMN, hx.2, add_zero]

theorem hasSupportGe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → KInf) (M : ℤ)
    (h : ∀ i ∈ s, HasSupportGe (f i) M) :
    HasSupportGe (∑ i ∈ s, f i) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSupportGe_zero M
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))) le_rfl

/-! ## `aeval θ P` 的底项与超越性 -/

/-- **求值展开**：`aeval θ P = Σ_{n∈supp P} a_n·θ^n`。 -/
theorem aeval_theta_sum (P : Polynomial (ZMod 2)) :
    Polynomial.aeval thetaInf P
      = P.sum (fun n a => algebraMap (ZMod 2) KInf a * thetaInf ^ n) := by
  classical
  induction P using Polynomial.induction_on' with
  | add A B hA hB =>
      rw [Polynomial.aeval_add, hA, hB]
      exact (Polynomial.sum_add_index A B
        (fun n a => algebraMap (ZMod 2) KInf a * thetaInf ^ n)
        (fun n => by simp) (fun n a b => by simp [map_add, add_mul])).symm
  | monomial n a =>
      rw [Polynomial.aeval_monomial]
      rw [Polynomial.sum_monomial_index _ _ (by simp)]

/-- **`aeval θ P` 的底项**：`u^{−deg P}`（`P ≠ 0`）。 -/
theorem hasBottomTerm_aeval_theta (P : Polynomial (ZMod 2)) (hP : P ≠ 0) :
    HasBottomTerm (Polynomial.aeval thetaInf P) (-(P.natDegree : ℤ)) := by
  classical
  set d : ℕ := P.natDegree with hd
  rw [aeval_theta_sum, Polynomial.sum_def]
  have hterm : ∀ n ∈ P.support,
      algebraMap (ZMod 2) KInf (P.coeff n) * thetaInf ^ n = thetaInf ^ n := by
    intro n hn
    have hne : P.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    rcases zmod_two_eq_zero_or_one (P.coeff n) with h0 | h1
    · exact absurd h0 hne
    · rw [h1, map_one, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hdmem : d ∈ P.support := by
    rw [Polynomial.mem_support_iff, hd, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  have hsplit : (∑ n ∈ P.support, thetaInf ^ n)
      = thetaInf ^ d + ∑ n ∈ P.support.erase d, thetaInf ^ n := by
    rw [← Finset.sum_erase_add _ _ hdmem]
    ring
  rw [hsplit]
  have hrest : HasSupportGe (∑ n ∈ P.support.erase d, thetaInf ^ n)
      ((-(d : ℤ)) + 1) := by
    apply hasSupportGe_finset_sum
    intro n hn
    rw [Finset.mem_erase] at hn
    obtain ⟨hnd, hnsupp⟩ := hn
    have hnle : n ≤ d := Polynomial.le_natDegree_of_mem_supp n hnsupp
    have hnlt : n < d := lt_of_le_of_ne hnle hnd
    have hle : (-(d : ℤ)) + 1 ≤ -(n : ℤ) := by
      have h' : (n : ℤ) + 1 ≤ (d : ℤ) := by exact_mod_cast hnlt
      linarith
    exact (hasBottomTerm_theta_pow n).1.mono hle
  have hbot : HasBottomTerm (thetaInf ^ d) (-(d : ℤ)) := hasBottomTerm_theta_pow d
  exact hbot.add hrest (by omega)

/-- **`θ` 在 `F₂` 上超越**。 -/
theorem transcendental_thetaInf : Transcendental (ZMod 2) thetaInf := by
  rw [transcendental_iff]
  intro P hPzero
  by_contra hP
  have hbot := hasBottomTerm_aeval_theta P hP
  rw [hPzero] at hbot
  simpa using hbot.2

end Omega
end Positive
end FormalDerivativeSchanuel
