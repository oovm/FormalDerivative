import FormalDerivativeSchanuel.Positive.CarlitzModulePolyG

/-!
# 一般素数幂 `q = p^f` 的顶项机器（25 号 · 「验收按所有 q」）

把 `q = 2` 的 `CarlitzModuleTop` 推广到一般有限域 `F`（`q = #F = p^f`）：

* `HasSupportLeG x M`：`x` 在 `u^k`（`k > M`）处系数为零；
* `HasTopG x M`：支撑上界 `M` 且 `u^M` 处系数非零（不要求等于 `1`，以适应 `F` 系数）；
* 顶项相乘/相加/`θ`-乘法/幂；
* `iterEvalG n = C_{θ^n}(u)` 的顶项为 `u^{q^n}`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open HahnSeries

variable {F : Type*} [Field F] [Fintype F]

/-- 支撑上界：`x` 在 `u^k`（`k > M`）处系数为零。 -/
def HasSupportLeG (x : LaurentSeries F) (M : ℤ) : Prop := ∀ k : ℤ, M < k → x.coeff k = 0

/-- 顶项：支撑上界为 `M`，且 `u^M` 处系数非零。 -/
def HasTopG (x : LaurentSeries F) (M : ℤ) : Prop :=
  HasSupportLeG x M ∧ x.coeff M ≠ 0

theorem hasSupportLeG_zero (M : ℤ) : HasSupportLeG (0 : LaurentSeries F) M := by
  intro k _
  simp

theorem HasSupportLeG.mono {x : LaurentSeries F} {M N : ℤ}
    (h : HasSupportLeG x M) (hMN : M ≤ N) : HasSupportLeG x N :=
  fun k hk => h k (lt_of_le_of_lt hMN hk)

/-! ## 基本元素的顶项 -/

/-- `u = u¹` 的顶项。 -/
theorem hasTopG_uG : HasTopG (uG F) 1 := by
  constructor
  · intro k hk
    show (single (1 : ℤ) (1 : F)).coeff k = 0
    exact coeff_single_of_ne (by omega)
  · show (single (1 : ℤ) (1 : F)).coeff 1 ≠ 0
    rw [coeff_single_same]
    exact one_ne_zero

/-- `1 = u⁰` 的顶项。 -/
theorem hasTopG_one : HasTopG (1 : LaurentSeries F) 0 := by
  constructor
  · intro k hk
    show (single (0 : ℤ) (1 : F)).coeff k = 0
    exact coeff_single_of_ne (by omega)
  · show (single (0 : ℤ) (1 : F)).coeff 0 ≠ 0
    rw [coeff_single_same]
    exact one_ne_zero

/-- `θ = u^{−1}` 的顶项。 -/
theorem hasTopG_thetaG : HasTopG (thetaG F) (-1) := by
  constructor
  · intro k hk
    rw [thetaG_eq_single]
    exact coeff_single_of_ne (by omega)
  · rw [thetaG_eq_single, coeff_single_same]
    exact one_ne_zero

/-! ## 乘法与加法 -/

/-- **支撑上界对乘法**。 -/
theorem HasSupportLeG.mul {x y : LaurentSeries F} {M N : ℤ}
    (hx : HasSupportLeG x M) (hy : HasSupportLeG y N) :
    HasSupportLeG (x * y) (M + N) := by
  intro k hk
  by_contra hk0
  have hmem : k ∈ (x * y).support := (mem_support _ _).mpr hk0
  have hsub := support_mul_subset (x := x) (y := y) hmem
  rw [Set.mem_add] at hsub
  obtain ⟨i, hi, j, hj, hij⟩ := hsub
  have hiM : i ≤ M := by
    by_contra h
    exact (mem_support x i).mp hi (hx i (lt_of_not_ge h))
  have hjN : j ≤ N := by
    by_contra h
    exact (mem_support y j).mp hj (hy j (lt_of_not_ge h))
  omega

/-- **顶项相乘**：指数相加、顶项系数相乘非零。 -/
theorem HasTopG.mul {x y : LaurentSeries F} {M N : ℤ}
    (hx : HasTopG x M) (hy : HasTopG y N) : HasTopG (x * y) (M + N) := by
  refine ⟨hx.1.mul hy.1, ?_⟩
  rw [HahnSeries.coeff_mul]
  have hsingle : ∀ ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support (M + N),
      x.coeff ij.1 * y.coeff ij.2
        = if ij = (M, N) then x.coeff M * y.coeff N else 0 := by
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij
    obtain ⟨hi, hj, hsum⟩ := hij
    by_cases hiM : i = M
    · subst hiM
      have hjN : j = N := by omega
      subst hjN
      rw [if_pos rfl]
    · have hlt : i < M := by
        have hle : i ≤ M := by
          by_contra h
          exact (mem_support x i).mp hi (hx.1 i (lt_of_not_ge h))
        omega
      have hjN : N < j := by omega
      rw [hy.1 j hjN, mul_zero]
      simp [hiM]
  have hmem : (M, N) ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support (M + N) := by
    rw [Finset.mem_antidiagonal]
    exact ⟨(mem_support x M).mpr (hx.2), (mem_support y N).mpr (hy.2), rfl⟩
  rw [Finset.sum_congr rfl hsingle, Finset.sum_eq_single (M, N)]
  · simp only [ite_true]
    exact mul_ne_zero hx.2 hy.2
  · intro ij _ hne
    simp [hne]
  · intro hnotin
    exact absurd hmem hnotin

/-- **支撑上界对加法**：取较大的界。 -/
theorem HasSupportLeG.add {x y : LaurentSeries F} {M N : ℤ}
    (hx : HasSupportLeG x M) (hy : HasSupportLeG y N) (hNM : N ≤ M) :
    HasSupportLeG (x + y) M := by
  intro k hk
  rw [HahnSeries.coeff_add, hx k hk]
  rw [hy k (lt_of_le_of_lt hNM hk), add_zero]

/-- **顶项对加法**：较大顶项不被较小支撑项影响。 -/
theorem HasTopG.add {x y : LaurentSeries F} {M N : ℤ}
    (hx : HasTopG x M) (hy : HasSupportLeG y N) (hNM : N < M) : HasTopG (x + y) M := by
  refine ⟨hx.1.add hy (le_of_lt hNM), ?_⟩
  rw [HahnSeries.coeff_add, hy M hNM, add_zero]
  exact hx.2

/-! ## 乘以 `θ`、幂与标量 -/

/-- **乘以 `θ`**：顶项指数下降 `1`。 -/
theorem HasTopG.theta_mul {x : LaurentSeries F} {M : ℤ} (hx : HasTopG x M) :
    HasTopG (thetaG F * x) (M - 1) := by
  constructor
  · intro k hk
    rw [thetaG_eq_single, HahnSeries.coeff_single_mul]
    rw [show k - (-1) = k + 1 from by ring, one_mul]
    exact hx.1 (k + 1) (by omega)
  · rw [thetaG_eq_single, HahnSeries.coeff_single_mul]
    have h : M - 1 - (-1) = M := by ring
    rw [h, one_mul]
    exact hx.2

/-- **顶项的幂**：指数乘以 `n`。 -/
theorem HasTopG.pow {x : LaurentSeries F} {M : ℤ} (hx : HasTopG x M) (n : ℕ) :
    HasTopG (x ^ n) ((n : ℤ) * M) := by
  induction n with
  | zero =>
      simpa using hasTopG_one (F := F)
  | succ n ih =>
      rw [pow_succ]
      have h := ih.mul hx
      rwa [show ((n : ℤ) * M + M) = ((n + 1 : ℕ) : ℤ) * M from by push_cast; ring] at h

/-- **支撑上界对自然数幂**。 -/
theorem HasSupportLeG.pow {x : LaurentSeries F} {M : ℤ} (hx : HasSupportLeG x M) (n : ℕ) :
    HasSupportLeG (x ^ n) ((n : ℤ) * M) := by
  induction n with
  | zero => simpa using (hasTopG_one (F := F)).1
  | succ n ih =>
      rw [pow_succ]
      have h := ih.mul hx
      rwa [show ((n : ℤ) * M + M) = ((n + 1 : ℕ) : ℤ) * M from by push_cast; ring] at h

/-- **非零标量乘保持顶项**。 -/
theorem HasTopG.const_mul {x : LaurentSeries F} {M : ℤ} (hx : HasTopG x M) {c : F}
    (hc : c ≠ 0) : HasTopG (algebraMap F (LaurentSeries F) c * x) M := by
  have hC : algebraMap F (LaurentSeries F) c = single (0 : ℤ) c := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  constructor
  · intro k hk
    rw [hC, HahnSeries.coeff_single_mul, sub_zero, hx.1 k hk, mul_zero]
  · rw [hC, HahnSeries.coeff_single_mul, sub_zero]
    exact mul_ne_zero hc hx.2

/-- **标量乘保持支撑上界**。 -/
theorem HasSupportLeG.const_mul {x : LaurentSeries F} {M : ℤ} (hx : HasSupportLeG x M)
    (c : F) : HasSupportLeG (algebraMap F (LaurentSeries F) c * x) M := by
  have hC : algebraMap F (LaurentSeries F) c = single (0 : ℤ) c := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  intro k hk
  rw [hC, HahnSeries.coeff_single_mul, sub_zero, hx k hk, mul_zero]

/-! ## `C_{θ^n}(u)` 的顶项 -/

/-- `C_{θ^n}` 在 `u` 处的值。 -/
noncomputable def iterEvalG (n : ℕ) : LaurentSeries F :=
  (carlitzThetaIterG F n).eval (uG F)

/-- **`iterEvalG n` 的顶项**：`u^{q^n}`。 -/
theorem hasTopG_iterEvalG (n : ℕ) :
    HasTopG (F := F) (iterEvalG (F := F) n) (((Fintype.card F ^ n : ℕ) : ℤ)) := by
  induction n with
  | zero =>
      simpa [iterEvalG, carlitzThetaIterG] using hasTopG_uG (F := F)
  | succ n ih =>
      have hq2 : (2 : ℤ) ≤ (Fintype.card F : ℤ) := by
        exact_mod_cast two_le_card F
      have htheta : HasTopG (thetaG F * iterEvalG (F := F) n)
          (((Fintype.card F ^ n : ℕ) : ℤ) - 1) := ih.theta_mul
      have hpow : HasTopG (iterEvalG (F := F) n ^ Fintype.card F)
          (((Fintype.card F ^ (n + 1) : ℕ) : ℤ)) := by
        have h := ih.pow (Fintype.card F)
        convert h using 2
        push_cast
        ring
      have hlt : (((Fintype.card F ^ n : ℕ) : ℤ) - 1)
          < (((Fintype.card F ^ (n + 1) : ℕ) : ℤ)) := by
        have h2 : ((Fintype.card F ^ (n + 1) : ℕ) : ℤ)
            = (Fintype.card F : ℤ) * ((Fintype.card F ^ n : ℕ) : ℤ) := by
          push_cast
          ring
        have hpos : (1 : ℤ) ≤ ((Fintype.card F ^ n : ℕ) : ℤ) := by
          have hpos' : 0 < Fintype.card F ^ n := pow_pos Fintype.card_pos n
          exact_mod_cast hpos'
        rw [h2]
        nlinarith
      have hsum := HasTopG.add (x := iterEvalG (F := F) n ^ Fintype.card F)
        (y := thetaG F * iterEvalG (F := F) n)
        (M := ((Fintype.card F ^ (n + 1) : ℕ) : ℤ))
        (N := ((Fintype.card F ^ n : ℕ) : ℤ) - 1) hpow htheta.1 hlt
      have hiter : iterEvalG (F := F) (n + 1)
          = iterEvalG (F := F) n ^ Fintype.card F + thetaG F * iterEvalG (F := F) n := by
        unfold iterEvalG
        rw [carlitzThetaIterG_succ, Polynomial.eval_comp, carlitzThetaPolyG_eval]
        ring
      rwa [hiter]
