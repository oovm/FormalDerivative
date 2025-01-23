import FormalDerivativeRiemann.OddCharRho

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 素位分裂偏差：一般奇特征基域上的平方根界

`SplittingBias` 在 `𝔽₅` 上证明了 `|Δ_n| ≤ 13/(4n)·5^{n/2}`。本文件把结论推广到
任意奇特征有限域 `k`（`q = #k`）。设

`Δ_n = Σ_{deg P = n} χ(P)`，`χ(P) = η(-1)^{deg P}·η(P(0))η(P(1))η(P(2))`，

其中 `η` 是 `k` 上的二次特征。主要结论：

* `card_irrMonicFinsetQ_mul_le`：`d·I_d ≤ q^d`（`I_d` 是 `d` 次首一不可约式的个数，
  它们都在 `X^{q^d} - X` 中「占用」`d` 个次数）；
* `BQ_eq_self_add`：`B_n = n·Δ_n + Σ_{d|n, d<n} d·S_d(n/d)`；
* `norm_BQ_le`：`‖B_n‖ ≤ 2·q^{n/2}`（`q ≡ 1 (mod 4)` 用特征根 `ρ`，`q ≡ 3 (mod 4)` 用
  `S_q = 0` 时的 `ρ = i√q`）；
* `norm_rest_le`：其余除数项 `≤ q/(q-1)·q^{n/2}`；
* `DeltaQ_bound_general`：`|Δ_n| ≤ (2 + q/(q-1))/n·q^{n/2}`（任意奇 `q`）；
* `DeltaQ_bound`：`|Δ_n| ≤ 13/(4n)·q^{n/2}`（`q ≥ 5`；此时 `q/(q-1) ≤ 5/4`，与 `𝔽₅`
  的常数一致）；
* `DeltaQ_bound_three`：`q = 3` 时同一估计给出 `7/(2n)·3^{n/2}`。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial
open scoped BigOperators

section SplittingBiasGeneral

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- `d` 次首一不可约式的 `m` 次特征和。 -/
noncomputable def SdegQ (d m : ℕ) : ℂ :=
  ∑ P ∈ irrMonicFinsetQ (k := k) d, chiQC k P ^ m

/-- 素位分裂偏差 `Δ_n = Σ_{deg P = n} χ(P)`。 -/
noncomputable def DeltaQ (n : ℕ) : ℂ := SdegQ (k := k) n 1

/-! ## 特征值的范数界 -/

theorem abs_quadraticChar_le_one (a : k) : |quadraticChar k a| ≤ 1 := by
  by_cases ha : a = 0
  · rw [ha, quadraticChar_zero]
    norm_num
  · rcases quadraticChar_dichotomy ha with h | h <;> rw [h] <;> norm_num

theorem abs_chiQ_le_one (P : k[X]) : |chiQ k P| ≤ 1 := by
  unfold chiQ
  have h1 : |quadraticChar k (-1) ^ P.natDegree| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_quadraticChar_le_one _)
  have h2 : |quadraticChar k (P.eval 0) * quadraticChar k (P.eval 1)
      * quadraticChar k (P.eval 2)| ≤ 1 := by
    have h20 := abs_quadraticChar_le_one (P.eval 0)
    have h21 := abs_quadraticChar_le_one (P.eval 1)
    have h22 := abs_quadraticChar_le_one (P.eval 2)
    rw [abs_mul, abs_mul]
    have h2' : |quadraticChar k (P.eval 0)| * |quadraticChar k (P.eval 1)| ≤ 1 := by
      have h := mul_le_mul h20 h21 (abs_nonneg _) (by norm_num : (0 : ℤ) ≤ 1)
      simpa using h
    have h22' : (0 : ℤ) ≤ |quadraticChar k (P.eval 2)| := abs_nonneg _
    have h1' : (0 : ℤ) ≤ |quadraticChar k (P.eval 0)| * |quadraticChar k (P.eval 1)| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [h2', h22, h22', h1']
  have := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num : (0 : ℤ) ≤ 1)
  simpa using this

theorem norm_chiQC_le_one (P : k[X]) : ‖chiQC k P‖ ≤ 1 := by
  unfold chiQC
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast abs_chiQ_le_one P

theorem norm_SdegQ_le_card (d m : ℕ) :
    ‖SdegQ (k := k) d m‖ ≤ ((irrMonicFinsetQ (k := k) d).card : ℝ) := by
  calc ‖SdegQ (k := k) d m‖ ≤ ∑ P ∈ irrMonicFinsetQ (k := k) d, ‖chiQC k P ^ m‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _P ∈ irrMonicFinsetQ (k := k) d, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro P _
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (norm_chiQC_le_one P)
    _ = ((irrMonicFinsetQ (k := k) d).card : ℝ) := by simp

/-! ## 计数引理：`d·I_d ≤ q^d` -/

theorem card_irrMonicFinsetQ_mul_le (d : ℕ) (hd : 1 ≤ d) :
    d * (irrMonicFinsetQ (k := k) d).card ≤ (Fintype.card k) ^ d := by
  classical
  have hcard : Nat.card k = Fintype.card k := Nat.card_eq_fintype_card
  have hdegf : 1 < (Fintype.card k) ^ d := Nat.one_lt_pow (by omega) Fintype.one_lt_card
  have hfne : (X ^ ((Fintype.card k) ^ d) - X : k[X]) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero hdegf
  have hdvd : ∀ P ∈ irrMonicFinsetQ (k := k) d, P ∣ (X ^ ((Fintype.card k) ^ d) - X : k[X]) := by
    intro P hP
    obtain ⟨hPm, hPi, hPd⟩ := mem_irrMonicFinsetQ.mp hP
    have h2 : P.natDegree ∣ P.natDegree := dvd_rfl
    have h := hPi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp h2
    rw [hPd, hcard] at h
    exact h
  have hnotdvd : ∀ P ∈ irrMonicFinsetQ (k := k) d, ∀ Q ∈ irrMonicFinsetQ (k := k) d,
      P ≠ Q → ¬ P ∣ Q := by
    intro P hP Q hQ hne hpq
    obtain ⟨hPm, hPi, hPd⟩ := mem_irrMonicFinsetQ.mp hP
    obtain ⟨hQm, -, hQd⟩ := mem_irrMonicFinsetQ.mp hQ
    obtain ⟨c, hc⟩ := hpq
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact hQm.ne_zero hc
    have hdeg : c.natDegree = 0 := by
      have h := hPm.natDegree_mul' hc0
      rw [← hc, hPd, hQd] at h
      omega
    have hcC : c = C (c.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    have hcoeff : c.coeff 0 = 1 := by
      have h1 : (P * c).leadingCoeff = 1 := by rw [← hc]; exact hQm
      rw [leadingCoeff_mul, hPm.leadingCoeff, one_mul, hcC, leadingCoeff_C] at h1
      exact h1
    exact hne (by rw [hc, hcC, hcoeff, map_one, mul_one])
  have hcop : (↑(irrMonicFinsetQ (k := k) d) : Set k[X]).Pairwise (fun P Q => IsCoprime P Q) := by
    intro P hP Q hQ hne
    exact (mem_irrMonicFinsetQ.mp hP).2.1.coprime_iff_not_dvd.mpr (hnotdvd P hP Q hQ hne)
  have hprod : (∏ P ∈ irrMonicFinsetQ (k := k) d, P) ∣ (X ^ ((Fintype.card k) ^ d) - X : k[X]) := by
    simpa only [id_eq] using Finset.prod_dvd_of_coprime (s := id) hcop hdvd
  have hmonic : ∀ P ∈ irrMonicFinsetQ (k := k) d, P.Monic := fun P hP =>
    (mem_irrMonicFinsetQ.mp hP).1
  have hdegprod : (∏ P ∈ irrMonicFinsetQ (k := k) d, P).natDegree
      = ∑ P ∈ irrMonicFinsetQ (k := k) d, P.natDegree := by
    simpa only [id_eq] using
      natDegree_prod_of_monic (s := irrMonicFinsetQ (k := k) d) (f := id) hmonic
  have hfdeg : (X ^ ((Fintype.card k) ^ d) - X : k[X]).natDegree = (Fintype.card k) ^ d :=
    Polynomial.natDegree_X_pow_sub_X (n := (Fintype.card k) ^ d) hdegf
  have hle := natDegree_le_of_dvd hprod hfne
  rw [hdegprod, hfdeg] at hle
  have hsum : (∑ P ∈ irrMonicFinsetQ (k := k) d, P.natDegree)
      = (irrMonicFinsetQ (k := k) d).card * d := by
    rw [Finset.sum_congr rfl (fun P hP => (mem_irrMonicFinsetQ.mp hP).2.2), Finset.sum_const,
      smul_eq_mul]
  rw [hsum] at hle
  calc d * (irrMonicFinsetQ (k := k) d).card
      = (irrMonicFinsetQ (k := k) d).card * d := Nat.mul_comm _ _
    _ ≤ (Fintype.card k) ^ d := hle

/-! ## 从 `B_n` 的除数和中取出 `d = n` 项 -/

theorem BQ_eq_self_add (n : ℕ) (hn : 1 ≤ n) :
    BQ (chiQC k) n
      = (n : ℂ) * DeltaQ (k := k) n
        + ∑ d ∈ n.divisors.erase n, (d : ℂ) * SdegQ (k := k) d (n / d) := by
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsplit : (∑ d ∈ n.divisors, (d : ℂ) * SdegQ (k := k) d (n / d))
      = (n : ℂ) * DeltaQ (k := k) n
        + ∑ d ∈ n.divisors.erase n, (d : ℂ) * SdegQ (k := k) d (n / d) := by
    rw [← Finset.sum_erase_add _ (fun d : ℕ => (d : ℂ) * SdegQ (k := k) d (n / d)) hmem,
      add_comm]
    congr 1
    rw [Nat.div_self (by omega)]
    simp [SdegQ, DeltaQ]
  calc BQ (chiQC k) n = ∑ d ∈ n.divisors, (d : ℂ) * SdegQ (k := k) d (n / d) := by
        simp only [BQ, SdegQ]
    _ = _ := hsplit

/-! ## `B_j` 的平方根界 -/

theorem norm_rho (hF : ringChar k ≠ 2) (h4 : 4 ∣ Fintype.card k - 1) :
    ‖rho k h4‖ = Real.sqrt (Fintype.card k : ℝ) := by
  have hmul := rho_mul_conj (F := k) hF h4
  have hns : Complex.normSq (rho k h4) = (Fintype.card k : ℝ) := by
    have h1 : ((Complex.normSq (rho k h4) : ℝ) : ℂ) = (Fintype.card k : ℂ) := by
      rw [← Complex.mul_conj]
      exact hmul
    have h2 : ((Complex.normSq (rho k h4) : ℝ) : ℂ) = ((Fintype.card k : ℝ) : ℂ) := by
      rw [h1]
      push_cast
      ring
    exact Complex.ofReal_injective h2
  have h2 : ‖rho k h4‖ ^ 2 = (Fintype.card k : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact hns
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

/-- `(√x)^j = √(x^j)`。 -/
theorem sqrt_pow_eq (x : ℝ) (hx : 0 ≤ x) (j : ℕ) : Real.sqrt x ^ j = Real.sqrt (x ^ j) := by
  induction j with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ih, Real.sqrt_mul (pow_nonneg hx n)]

theorem norm_rho_pow (hF : ringChar k ≠ 2) (h4 : 4 ∣ Fintype.card k - 1) (j : ℕ) :
    ‖rho k h4 ^ j‖ = Real.sqrt ((Fintype.card k : ℝ) ^ j) := by
  rw [norm_pow, norm_rho hF h4, sqrt_pow_eq _ (by positivity)]

/-- `B_j` 的三角不等式界：`‖B_j‖ ≤ 2·√(q^j)`。`q ≡ 1 (mod 4)` 用 `ρ` 的精确公式，
`q ≡ 3 (mod 4)` 用 `S_q = 0` 时的 `ρ = i√q`。 -/
theorem norm_BQ_le (hk : ringChar k ≠ 2) (j : ℕ) (hj : 1 ≤ j) :
    ‖BQ (chiQC k) j‖ ≤ 2 * Real.sqrt ((Fintype.card k : ℝ) ^ j) := by
  have hodd := FiniteField.odd_card_of_char_ne_two hk
  have h4 : Fintype.card k % 4 = 1 ∨ Fintype.card k % 4 = 3 := by
    have hlt : Fintype.card k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hmod2 : (Fintype.card k % 4) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 4)]
      exact hodd
    have hcases : Fintype.card k % 4 = 0 ∨ Fintype.card k % 4 = 1
        ∨ Fintype.card k % 4 = 2 ∨ Fintype.card k % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · rw [h] at hmod2; norm_num at hmod2
    · left; exact h
    · rw [h] at hmod2; norm_num at hmod2
    · right; exact h
  rcases h4 with h4 | h4
  · have hdvd : 4 ∣ Fintype.card k - 1 := by
      have h : Fintype.card k = 4 * (Fintype.card k / 4) + 1 := by
        have := Nat.div_add_mod (Fintype.card k) 4
        omega
      exact ⟨Fintype.card k / 4, by omega⟩
    rw [BQ_eq_rho (F := k) hk hdvd j hj]
    calc ‖-(rho k hdvd ^ j + (starRingEnd ℂ) (rho k hdvd) ^ j)‖
        = ‖rho k hdvd ^ j + (starRingEnd ℂ) (rho k hdvd) ^ j‖ := norm_neg _
      _ ≤ ‖rho k hdvd ^ j‖ + ‖(starRingEnd ℂ) (rho k hdvd) ^ j‖ := norm_add_le _ _
      _ = ‖rho k hdvd ^ j‖ + ‖rho k hdvd ^ j‖ := by
          rw [norm_pow, norm_pow, Complex.norm_conj]
      _ = 2 * Real.sqrt ((Fintype.card k : ℝ) ^ j) := by
          rw [norm_rho_pow hk hdvd]; ring
  · have hsq : Sq k = 0 := Sq_eq_zero_of_mod_four_three h4
    have hqpos : (0 : ℝ) ≤ (Fintype.card k : ℝ) := by positivity
    set ρ : ℂ := Complex.I * ((Real.sqrt (Fintype.card k : ℝ) : ℝ) : ℂ) with hρdef
    have hρ2 : ρ ^ 2 = -((Fintype.card k : ℝ) : ℂ) := by
      have hI2 : Complex.I ^ 2 = (-1 : ℂ) := by rw [pow_two, Complex.I_mul_I]
      have hsq' : (((Real.sqrt (Fintype.card k : ℝ)) : ℝ) : ℂ) ^ 2
          = ((Fintype.card k : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hqpos]
      rw [hρdef, mul_pow, hI2, hsq']
      ring
    have hroot : ρ ^ 2 + ((Sq k : ℤ) : ℂ) * ρ + (Fintype.card k : ℂ) = 0 := by
      rw [hsq, hρ2]
      push_cast
      ring
    have hρnorm : ‖ρ‖ = Real.sqrt (Fintype.card k : ℝ) := by
      rw [hρdef, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hρpow : ‖ρ ^ j‖ = Real.sqrt ((Fintype.card k : ℝ) ^ j) := by
      rw [norm_pow, hρnorm, sqrt_pow_eq _ (by positivity)]
    rw [BQ_closed_form (k := k) hk hroot j hj]
    have hcast : ((Sq k : ℤ) : ℂ) = 0 := by rw [hsq]; simp
    calc ‖-(ρ ^ j + (-((Sq k : ℤ) : ℂ) - ρ) ^ j)‖
        = ‖ρ ^ j + (-((Sq k : ℤ) : ℂ) - ρ) ^ j‖ := norm_neg _
      _ = ‖ρ ^ j + (-ρ) ^ j‖ := by rw [hcast]; ring_nf
      _ ≤ ‖ρ ^ j‖ + ‖(-ρ) ^ j‖ := norm_add_le _ _
      _ = ‖ρ ^ j‖ + ‖ρ ^ j‖ := by rw [norm_pow, norm_pow, norm_neg]
      _ = 2 * Real.sqrt ((Fintype.card k : ℝ) ^ j) := by
          rw [hρpow]; ring

/-! ## 其余除数项的几何级数界 -/

theorem norm_rest_le (n : ℕ) (hn : 1 ≤ n) (hq : 3 ≤ Fintype.card k) :
    ‖∑ d ∈ n.divisors.erase n, (d : ℂ) * SdegQ (k := k) d (n / d)‖
      ≤ (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1)
        * Real.sqrt ((Fintype.card k : ℝ) ^ n) := by
  classical
  have hq3 : (3 : ℝ) ≤ (Fintype.card k : ℝ) := by exact_mod_cast hq
  have h1 : ‖∑ d ∈ n.divisors.erase n, (d : ℂ) * SdegQ (k := k) d (n / d)‖
      ≤ ∑ d ∈ n.divisors.erase n, (Fintype.card k : ℝ) ^ d := by
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mem_erase, Nat.mem_divisors] at hd
    obtain ⟨hdne, hdvd, hn0⟩ := hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hn0 (zero_dvd_iff.mp hdvd)
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hI : (d : ℝ) * ((irrMonicFinsetQ (k := k) d).card : ℝ) ≤ (Fintype.card k : ℝ) ^ d := by
      have h := card_irrMonicFinsetQ_mul_le (k := k) d hd1
      exact_mod_cast h
    calc ‖(d : ℂ) * SdegQ (k := k) d (n / d)‖ = (d : ℝ) * ‖SdegQ (k := k) d (n / d)‖ := by
          rw [norm_mul, Complex.norm_natCast]
      _ ≤ (d : ℝ) * ((irrMonicFinsetQ (k := k) d).card : ℝ) :=
          mul_le_mul_of_nonneg_left (norm_SdegQ_le_card d (n / d)) (by positivity)
      _ ≤ (Fintype.card k : ℝ) ^ d := hI
  have h2 : ∑ d ∈ n.divisors.erase n, (Fintype.card k : ℝ) ^ d
      ≤ ∑ d ∈ Finset.range (n / 2 + 1), (Fintype.card k : ℝ) ^ d := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      rw [Finset.mem_erase, Nat.mem_divisors] at hd
      rw [Finset.mem_range]
      have hhalf := dvd_le_half hd.2.1 hd.1 hn
      omega
    · intro d _ _; positivity
  have hqne : (Fintype.card k : ℝ) ≠ 1 := by linarith
  have h3 : ∑ d ∈ Finset.range (n / 2 + 1), (Fintype.card k : ℝ) ^ d
      = ((Fintype.card k : ℝ) ^ (n / 2 + 1) - 1) / ((Fintype.card k : ℝ) - 1) :=
    geom_sum_eq hqne _
  have hqp : (0 : ℝ) < (Fintype.card k : ℝ) := by linarith
  have h4 : ((Fintype.card k : ℝ) ^ (n / 2 + 1) - 1) / ((Fintype.card k : ℝ) - 1)
      ≤ (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1)
        * (Fintype.card k : ℝ) ^ (n / 2) := by
    rw [pow_succ, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by linarith : (0 : ℝ) ≤ (Fintype.card k : ℝ) - 1)
    nlinarith [pow_pos hqp (n / 2)]
  have h5 : (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1) * (Fintype.card k : ℝ) ^ (n / 2)
      ≤ (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1)
        * Real.sqrt ((Fintype.card k : ℝ) ^ n) := by
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (by linarith))
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul]
    apply pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (Fintype.card k : ℝ))
    omega
  calc ‖∑ d ∈ n.divisors.erase n, (d : ℂ) * SdegQ (k := k) d (n / d)‖
      ≤ ∑ d ∈ n.divisors.erase n, (Fintype.card k : ℝ) ^ d := h1
    _ ≤ ∑ d ∈ Finset.range (n / 2 + 1), (Fintype.card k : ℝ) ^ d := h2
    _ = ((Fintype.card k : ℝ) ^ (n / 2 + 1) - 1) / ((Fintype.card k : ℝ) - 1) := h3
    _ ≤ (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1)
        * (Fintype.card k : ℝ) ^ (n / 2) := h4
    _ ≤ _ := h5

/-! ## 主定理 -/

theorem DeltaQ_bound_general (n : ℕ) (hn : 1 ≤ n) (hk : ringChar k ≠ 2)
    (hq : 3 ≤ Fintype.card k) :
    ‖DeltaQ (k := k) n‖
      ≤ (2 + (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1)) / n
        * Real.sqrt ((Fintype.card k : ℝ) ^ n) := by
  set R : ℂ := ∑ d ∈ n.divisors.erase n, (d : ℂ) * SdegQ (k := k) d (n / d) with hRdef
  have hdec : BQ (chiQC k) n = (n : ℂ) * DeltaQ (k := k) n + R := by
    rw [BQ_eq_self_add n hn, hRdef]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmain : (n : ℝ) * ‖DeltaQ (k := k) n‖
      ≤ (2 + (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1))
        * Real.sqrt ((Fintype.card k : ℝ) ^ n) := by
    have h1 : (n : ℝ) * ‖DeltaQ (k := k) n‖ = ‖(n : ℂ) * DeltaQ (k := k) n‖ := by
      rw [norm_mul, Complex.norm_natCast]
    have h2 : (n : ℂ) * DeltaQ (k := k) n = BQ (chiQC k) n - R := by
      rw [hdec]; ring
    rw [h1, h2]
    calc ‖BQ (chiQC k) n - R‖ ≤ ‖BQ (chiQC k) n‖ + ‖R‖ := norm_sub_le _ _
      _ ≤ 2 * Real.sqrt ((Fintype.card k : ℝ) ^ n)
            + (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1)
              * Real.sqrt ((Fintype.card k : ℝ) ^ n) :=
          add_le_add (norm_BQ_le hk n hn) (norm_rest_le n hn hq)
      _ = (2 + (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1))
            * Real.sqrt ((Fintype.card k : ℝ) ^ n) := by ring
  rw [show (2 + (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1)) / n
        * Real.sqrt ((Fintype.card k : ℝ) ^ n)
      = ((2 + (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1))
        * Real.sqrt ((Fintype.card k : ℝ) ^ n)) / n from by ring]
  exact (le_div_iff₀ hnpos).mpr (by rw [mul_comm]; exact hmain)

/-- **主定理**：`q ≥ 5` 时 `|Δ_n| ≤ 13/(4n)·q^{n/2}`（与 `𝔽₅` 情形常数一致）。 -/
theorem DeltaQ_bound (n : ℕ) (hn : 1 ≤ n) (hk : ringChar k ≠ 2)
    (hq : 5 ≤ Fintype.card k) :
    ‖DeltaQ (k := k) n‖ ≤ 13 / (4 * n) * Real.sqrt ((Fintype.card k : ℝ) ^ n) := by
  have hq5 : (5 : ℝ) ≤ (Fintype.card k : ℝ) := by exact_mod_cast hq
  have hgen := DeltaQ_bound_general (k := k) n hn hk (by omega)
  have hconst : 2 + (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1) ≤ 13 / 4 := by
    have hpos : (0 : ℝ) < (Fintype.card k : ℝ) - 1 := by linarith
    have key : (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1) ≤ 5 / 4 := by
      rw [div_le_iff₀ hpos]
      nlinarith
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc ‖DeltaQ (k := k) n‖
      ≤ (2 + (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1)) / n
        * Real.sqrt ((Fintype.card k : ℝ) ^ n) := hgen
    _ ≤ (13 / 4) / n * Real.sqrt ((Fintype.card k : ℝ) ^ n) := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact div_le_div_of_nonneg_right hconst (by positivity)
    _ = 13 / (4 * n) * Real.sqrt ((Fintype.card k : ℝ) ^ n) := by
        field_simp

/-- `q = 3` 时同一估计给出 `|Δ_n| ≤ 7/(2n)·3^{n/2}`：此时 `q/(q-1) = 3/2`，常数比
`13/4` 略松（`13/4` 需要更精细的除数结构估计）。 -/
theorem DeltaQ_bound_three (n : ℕ) (hn : 1 ≤ n) (hk : ringChar k ≠ 2)
    (hq : Fintype.card k = 3) :
    ‖DeltaQ (k := k) n‖ ≤ 7 / (2 * n) * Real.sqrt ((Fintype.card k : ℝ) ^ n) := by
  have hgen := DeltaQ_bound_general (k := k) n hn hk (by omega : 3 ≤ Fintype.card k)
  have hconst : 2 + (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1) ≤ 7 / 2 := by
    rw [hq]
    norm_num
  calc ‖DeltaQ (k := k) n‖
      ≤ (2 + (Fintype.card k : ℝ) / ((Fintype.card k : ℝ) - 1)) / n
        * Real.sqrt ((Fintype.card k : ℝ) ^ n) := hgen
    _ ≤ (7 / 2) / n * Real.sqrt ((Fintype.card k : ℝ) ^ n) := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact div_le_div_of_nonneg_right hconst (by positivity)
    _ = 7 / (2 * n) * Real.sqrt ((Fintype.card k : ℝ) ^ n) := by
        field_simp

end SplittingBiasGeneral
