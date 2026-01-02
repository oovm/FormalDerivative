import FormalDerivativeSchanuel.Positive.CarlitzModulePoly

/-!
# 顶项与支撑上界（25 号 · 第 3 步·二元实例，q = 2）

在 `k∞ = F₂((u))` 中建立顶项演算：

* `HasSupportLe x M`：`x` 在 `u^k`（`k > M`）处系数为零；
* `HasTopTerm x M`：`HasSupportLe x M` 且 `x` 的 `u^M` 系数为 `1`。

关键结论：

* `u` 的顶项为 `u¹`；`θ = u^{−1}` 乘法的顶项下降 1；
* 顶项相乘：指数相加、系数相乘（首项系数 1 保持）；
* `iterEval n := C_{θ^n}(u)` 的顶项为 `u^{2^n}`。

这正是下一步把 `C_A(1/θ)` 的极点阶识别为 `2^{deg A}` 的度量基础。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open HahnSeries

/-- 支撑上界：`x` 在 `u^k`（`k > M`）处系数为零。 -/
def HasSupportLe (x : KInf) (M : ℤ) : Prop := ∀ k : ℤ, M < k → x.coeff k = 0

/-- 顶项：支撑上界为 `M`，且 `u^M` 处系数为 `1`。 -/
def HasTopTerm (x : KInf) (M : ℤ) : Prop := HasSupportLe x M ∧ x.coeff M = 1

theorem hasSupportLe_zero (M : ℤ) : HasSupportLe (0 : KInf) M := by
  intro k _
  simp

theorem HasSupportLe.mono {x : KInf} {M N : ℤ} (h : HasSupportLe x M) (hMN : M ≤ N) :
    HasSupportLe x N :=
  fun k hk => h k (lt_of_le_of_lt hMN hk)

/-! ## 基本元素的顶项 -/

/-- `u = u¹` 的顶项。 -/
theorem hasTopTerm_uInf : HasTopTerm uInf 1 := by
  constructor
  · intro k hk
    show (HahnSeries.single (1 : ℤ) (1 : ZMod 2)).coeff k = 0
    exact HahnSeries.coeff_single_of_ne (by omega)
  · show (HahnSeries.single (1 : ℤ) (1 : ZMod 2)).coeff 1 = 1
    exact HahnSeries.coeff_single_same _ _

/-- `1 = u⁰` 的顶项。 -/
theorem hasTopTerm_one : HasTopTerm (1 : KInf) 0 := by
  constructor
  · intro k hk
    show (HahnSeries.single (0 : ℤ) (1 : ZMod 2)).coeff k = 0
    exact HahnSeries.coeff_single_of_ne (by omega)
  · show (HahnSeries.single (0 : ℤ) (1 : ZMod 2)).coeff 0 = 1
    exact HahnSeries.coeff_single_same _ _

/-! ## 乘法与加法 -/

/-- **支撑上界对乘法**：`M` 与 `N` 的界相加。 -/
theorem HasSupportLe.mul {x y : KInf} {M N : ℤ}
    (hx : HasSupportLe x M) (hy : HasSupportLe y N) :
    HasSupportLe (x * y) (M + N) := by
  intro k hk
  by_contra hk0
  have hmem : k ∈ (x * y).support := (HahnSeries.mem_support _ _).mpr hk0
  have hsub := HahnSeries.support_mul_subset (x := x) (y := y) hmem
  rw [Set.mem_add] at hsub
  obtain ⟨i, hi, j, hj, hij⟩ := hsub
  have hiM : i ≤ M := by
    by_contra h
    exact (HahnSeries.mem_support x i).mp hi (hx i (lt_of_not_ge h))
  have hjN : j ≤ N := by
    by_contra h
    exact (HahnSeries.mem_support y j).mp hj (hy j (lt_of_not_ge h))
  omega

/-- **顶项相乘**：指数相加、首项系数保持 `1`。 -/
theorem HasTopTerm.mul {x y : KInf} {M N : ℤ}
    (hx : HasTopTerm x M) (hy : HasTopTerm y N) :
    HasTopTerm (x * y) (M + N) := by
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
    · have hlt : i < M := by
        have hle : i ≤ M := by
          by_contra h
          exact (HahnSeries.mem_support x i).mp hi (hx.1 i (lt_of_not_ge h))
        omega
      have hjN : N < j := by omega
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

/-- **支撑上界对加法**：取较大的界。 -/
theorem HasSupportLe.add {x y : KInf} {M N : ℤ}
    (hx : HasSupportLe x M) (hy : HasSupportLe y N) (hNM : N ≤ M) :
    HasSupportLe (x + y) M := by
  intro k hk
  rw [HahnSeries.coeff_add, hx k hk]
  have hNk : N < k := lt_of_le_of_lt hNM hk
  rw [hy k hNk, add_zero]

/-- **顶项对加法**：较大顶项不被较小项影响。 -/
theorem HasTopTerm.add {x y : KInf} {M N : ℤ}
    (hx : HasTopTerm x M) (hy : HasSupportLe y N) (hNM : N < M) :
    HasTopTerm (x + y) M := by
  refine ⟨hx.1.add hy (le_of_lt hNM), ?_⟩
  rw [HahnSeries.coeff_add, hx.2, hy M hNM, add_zero]

/-! ## 乘以 `θ` 与幂 -/

/-- `θ = u^{−1}` 的支撑上界。 -/
theorem hasSupportLe_thetaInf : HasSupportLe thetaInf (-1) := by
  intro k hk
  rw [thetaInf_eq_single, HahnSeries.coeff_single_of_ne (by omega)]

/-- **乘以 `θ`**：顶项指数下降 `1`。 -/
theorem HasTopTerm.theta_mul {x : KInf} {M : ℤ} (hx : HasTopTerm x M) :
    HasTopTerm (thetaInf * x) (M - 1) := by
  constructor
  · intro k hk
    rw [thetaInf_eq_single, HahnSeries.coeff_single_mul]
    rw [show k - (-1) = k + 1 from by ring]
    have hk' : M < k + 1 := by omega
    rw [hx.1 (k + 1) hk', mul_zero]
  · rw [thetaInf_eq_single, HahnSeries.coeff_single_mul]
    have h : M - 1 - (-1) = M := by ring
    rw [h, hx.2, mul_one]

/-- **顶项的幂**：指数乘以 `n`。 -/
theorem HasTopTerm.pow {x : KInf} {M : ℤ} (hx : HasTopTerm x M) (n : ℕ) :
    HasTopTerm (x ^ n) ((n : ℤ) * M) := by
  induction n with
  | zero =>
      simpa using hasTopTerm_one
  | succ n ih =>
      rw [pow_succ]
      have h := ih.mul hx
      rwa [show ((n : ℤ) * M + M) = ((n + 1 : ℕ) : ℤ) * M from by push_cast; ring] at h

/-! ## `C_{θ^n}(u)` 的顶项 -/

/-- `C_{θ^n}` 在 `u` 处的值。 -/
noncomputable def iterEval (n : ℕ) : KInf := (carlitzThetaIter n).eval uInf

/-- **`iterEval n` 的顶项**：`u^{2^n}`。 -/
theorem hasTopTerm_iterEval (n : ℕ) :
    HasTopTerm (iterEval n) (((2 ^ n : ℕ) : ℤ)) := by
  induction n with
  | zero =>
      simpa [iterEval, carlitzThetaIter] using hasTopTerm_uInf
  | succ n ih =>
      have htheta : HasTopTerm (thetaInf * iterEval n) (((2 ^ n : ℕ) : ℤ) - 1) :=
        ih.theta_mul
      have hsq : HasTopTerm (iterEval n ^ 2)
          (((2 : ℤ)) * (((2 ^ n : ℕ) : ℤ))) := ih.pow 2
      have hsq' : HasTopTerm (iterEval n ^ 2) (((2 ^ (n + 1) : ℕ) : ℤ)) := by
        convert hsq using 2
        push_cast
        ring
      have hlt : (((2 ^ n : ℕ) : ℤ) - 1) < (((2 ^ (n + 1) : ℕ) : ℤ)) := by
        have hpos : (0 : ℤ) < ((2 ^ n : ℕ) : ℤ) := by positivity
        have h2 : ((2 ^ (n + 1) : ℕ) : ℤ) = 2 * ((2 ^ n : ℕ) : ℤ) := by
          rw [pow_succ]; push_cast; ring
        rw [h2]
        linarith
      have hsum := hsq'.add htheta.1 hlt
      have hiter : iterEval (n + 1) = iterEval n ^ 2 + thetaInf * iterEval n := by
        unfold iterEval
        rw [carlitzThetaIter_succ, Polynomial.eval_comp, carlitzThetaPoly_eval]
        ring
      rw [hiter]
      exact hsum

end Omega
end Positive
end FormalDerivativeSchanuel
