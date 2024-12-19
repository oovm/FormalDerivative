import FormalDerivativeRiemann.F5Exact

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 素位分裂偏差：`Δ_n` 的平方根界

`F5Exact` 把 `B_n` 认同为 `N_aff(5^n) - 5^n`。本文件从同一个 `B_n` 中取出
`d = n` 项 `n·Δ_n`，其中

`Δ_n = Σ_{deg P = n} χ(P)`

是「分裂的一次素位减惰性的一次素位」。其余除数项的 `d ≤ n/2`，而 `d 次首一
不可约式的个数 I_d` 满足 `d·I_d ≤ 5^d`（它们在 `𝔽_{5^d}` 中的根集互不相交）。
于是

`n·|Δ_n| ≤ |B_n| + (5/4)·5^{n/2} ≤ (13/4)·5^{n/2}`，

即 `|Δ_n| ≤ 13/(4n)·5^{n/2}`。回归检查：`B_2 = 2·Δ_2 + 2 = 6`，`Δ_2 = 2`。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial

/-- `d` 次首一不可约式的 `m` 次特征和。 -/
noncomputable def Sdeg (d m : ℕ) : ℤ :=
  ∑ P ∈ irrMonicFinset d, chi5Z P ^ m

/-- 素位分裂偏差 `Δ_n = Σ_{deg P = n} χ(P)`。 -/
noncomputable def Delta5 (n : ℕ) : ℤ := Sdeg n 1

theorem sq_abs_eta5Z_le_one (a : ZMod 5) : |eta5Z a| ≤ 1 := by
  fin_cases a <;> decide

theorem abs_chi5Z_le_one (P : (ZMod 5)[X]) : |chi5Z P| ≤ 1 := by
  unfold chi5Z
  rw [abs_mul, abs_mul]
  have h1 := sq_abs_eta5Z_le_one (P.eval 0)
  have h2 := sq_abs_eta5Z_le_one (P.eval 1)
  have h3 := sq_abs_eta5Z_le_one (P.eval 2)
  have h12 : |eta5Z (P.eval 0)| * |eta5Z (P.eval 1)| ≤ 1 := by
    have := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num : (0 : ℤ) ≤ 1)
    simpa using this
  have := mul_le_mul h12 h3 (abs_nonneg _) (by norm_num : (0 : ℤ) ≤ 1)
  simpa using this

theorem abs_Sdeg_le_card (d m : ℕ) : |Sdeg d m| ≤ ((irrMonicFinset d).card : ℤ) := by
  calc |Sdeg d m| ≤ ∑ P ∈ irrMonicFinset d, |chi5Z P ^ m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ P ∈ irrMonicFinset d, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro P _
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_chi5Z_le_one P)
    _ = ((irrMonicFinset d).card : ℤ) := by simp

/-- `B_n` 的除数和中取出 `d = n` 项。 -/
theorem BZ5_eq_self_add (n : ℕ) (hn : 1 ≤ n) :
    BZ5 n = n * Delta5 n + ∑ d ∈ n.divisors.erase n, (d : ℤ) * Sdeg d (n / d) := by
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsplit : (∑ d ∈ n.divisors, (d : ℤ) * Sdeg d (n / d))
      = n * Delta5 n + ∑ d ∈ n.divisors.erase n, (d : ℤ) * Sdeg d (n / d) := by
    rw [← Finset.sum_erase_add _ (fun d : ℕ => (d : ℤ) * Sdeg d (n / d)) hmem, add_comm]
    congr 1
    rw [Nat.div_self (by omega)]
    simp [Sdeg, Delta5]
  calc BZ5 n = ∑ d ∈ n.divisors, (d : ℤ) * Sdeg d (n / d) := by
        simp only [BZ5, Sdeg]
    _ = _ := hsplit

/-- 真除数的上界：`d ∣ n`、`d ≠ n`、`n ≥ 1` 推出 `d ≤ n/2`。 -/
theorem dvd_le_half {d n : ℕ} (hd : d ∣ n) (hne : d ≠ n) (hn : 1 ≤ n) : d ≤ n / 2 := by
  obtain ⟨k, hk⟩ := hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hk
    omega
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk
    omega
  have hk1 : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    exact hne hk.symm
  have hk2 : 2 ≤ k := by omega
  calc d = d * 2 / 2 := (Nat.mul_div_cancel d (by norm_num)).symm
    _ ≤ d * k / 2 := Nat.div_le_div_right (Nat.mul_le_mul_left d hk2)
    _ = n / 2 := by rw [← hk]

/-- `d 次首一不可约式个数 I_d` 满足 `d·I_d ≤ 5^d`。 -/
theorem card_irrMonicFinset_mul_le (d : ℕ) (hd : 1 ≤ d) :
    d * (irrMonicFinset d).card ≤ 5 ^ d := by
  classical
  have hcard : Fintype.card (F5j d) = 5 ^ d := card_F5j hd
  set S : (ZMod 5)[X] → Finset (F5j d) :=
    fun P => Finset.univ.filter (fun x => minpoly (ZMod 5) x = P) with hS
  have hdisj : (↑(irrMonicFinset d) : Set (ZMod 5)[X]).PairwiseDisjoint S := by
    intro P _ Q _ hPQ
    exact Finset.disjoint_left.mpr (fun x hx hy => by
      rw [hS, Finset.mem_filter] at hx hy
      exact hPQ (hx.2.symm.trans hy.2))
  have hScard : ∀ P ∈ irrMonicFinset d, (S P).card = d := by
    intro P hP
    obtain ⟨hPm, hPi, hPd⟩ := mem_irrMonicFinset.mp hP
    have h := card_minpoly_fiber (K := F5j d) d hcard hPm hPi
    rw [hPd] at h
    simpa using h
  calc d * (irrMonicFinset d).card = ∑ P ∈ irrMonicFinset d, (S P).card := by
        rw [Finset.sum_congr rfl hScard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ((irrMonicFinset d).biUnion S).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card (F5j d) := Finset.card_le_univ _
    _ = 5 ^ d := hcard

/-- 剩余素幂项的总贡献不超过 `(5/4)·5^{n/2}`。 -/
theorem remainder_bound (n : ℕ) (hn : 1 ≤ n) :
    |(((∑ d ∈ n.divisors.erase n, (d : ℤ) * Sdeg d (n / d)) : ℤ) : ℝ)|
      ≤ (5 / 4 : ℝ) * Real.sqrt ((5 : ℝ) ^ n) := by
  classical
  have h1 : |∑ d ∈ n.divisors.erase n, (d : ℤ) * Sdeg d (n / d)|
      ≤ ∑ d ∈ n.divisors.erase n, (5 : ℤ) ^ d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mem_erase, Nat.mem_divisors] at hd
    obtain ⟨hdne, hdvd, hn0⟩ := hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hn0 (zero_dvd_iff.mp hdvd)
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hI : (d : ℤ) * ((irrMonicFinset d).card : ℤ) ≤ (5 : ℤ) ^ d := by
      have := card_irrMonicFinset_mul_le d hd1
      exact_mod_cast this
    have hS := abs_Sdeg_le_card d (n / d)
    calc |(d : ℤ) * Sdeg d (n / d)| = (d : ℤ) * |Sdeg d (n / d)| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (d : ℤ))]
      _ ≤ (d : ℤ) * ((irrMonicFinset d).card : ℤ) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ ≤ (5 : ℤ) ^ d := hI
  have h1R : |(((∑ d ∈ n.divisors.erase n, (d : ℤ) * Sdeg d (n / d)) : ℤ) : ℝ)|
      ≤ ∑ d ∈ n.divisors.erase n, (5 : ℝ) ^ d := by
    have hcast : ((|∑ d ∈ n.divisors.erase n, (d : ℤ) * Sdeg d (n / d)| : ℤ) : ℝ)
        ≤ ((∑ d ∈ n.divisors.erase n, (5 : ℤ) ^ d : ℤ) : ℝ) := by exact_mod_cast h1
    rw [Int.cast_abs] at hcast
    have hR : ((∑ d ∈ n.divisors.erase n, (5 : ℤ) ^ d : ℤ) : ℝ)
        = ∑ d ∈ n.divisors.erase n, (5 : ℝ) ^ d := by
      rw [Int.cast_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [Int.cast_pow, Int.cast_ofNat]
    rwa [hR] at hcast
  have h2 : (∑ d ∈ n.divisors.erase n, (5 : ℝ) ^ d)
      ≤ ∑ d ∈ Finset.range (n / 2 + 1), (5 : ℝ) ^ d := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      rw [Finset.mem_erase, Nat.mem_divisors] at hd
      rw [Finset.mem_range]
      have := dvd_le_half hd.2.1 hd.1 hn
      omega
    · intro d _ _; positivity
  have h3 : (∑ d ∈ Finset.range (n / 2 + 1), (5 : ℝ) ^ d)
      = ((5 : ℝ) ^ (n / 2 + 1) - 1) / 4 := by
    rw [geom_sum_eq (by norm_num : (5 : ℝ) ≠ 1)]
    norm_num
  have h4 : (∑ d ∈ Finset.range (n / 2 + 1), (5 : ℝ) ^ d)
      ≤ (5 / 4) * (5 : ℝ) ^ (n / 2) := by
    rw [h3, pow_succ]
    have h5 : (0 : ℝ) ≤ (5 : ℝ) ^ (n / 2) := by positivity
    nlinarith
  have h6 : (5 : ℝ) ^ (n / 2) ≤ Real.sqrt ((5 : ℝ) ^ n) := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul]
    apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5)
    omega
  calc |(((∑ d ∈ n.divisors.erase n, (d : ℤ) * Sdeg d (n / d)) : ℤ) : ℝ)|
      ≤ ∑ d ∈ n.divisors.erase n, (5 : ℝ) ^ d := h1R
    _ ≤ ∑ d ∈ Finset.range (n / 2 + 1), (5 : ℝ) ^ d := h2
    _ ≤ (5 / 4) * (5 : ℝ) ^ (n / 2) := h4
    _ ≤ (5 / 4) * Real.sqrt ((5 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left h6 (by norm_num)

/-- 点数误差给出 `|B_n| ≤ 2·5^{n/2}`。 -/
theorem abs_BZ5_le (n : ℕ) (hn : 1 ≤ n) :
    |(BZ5 n : ℝ)| ≤ 2 * Real.sqrt ((5 : ℝ) ^ n) := by
  have hsq : (BZ5 n : ℝ) ^ 2 ≤ 4 * (5 : ℝ) ^ n := by
    have h := E5_sq_bound n hn
    rwa [E5_eq_BZ5 n hn] at h
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt ((BZ5 n : ℝ) ^ 2) ≤ Real.sqrt (4 * (5 : ℝ) ^ n) := Real.sqrt_le_sqrt hsq
    _ = 2 * Real.sqrt ((5 : ℝ) ^ n) := by
        rw [show (4 : ℝ) = 2 ^ 2 from by norm_num,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- **主定理**：`|Δ_n| ≤ 13/(4n)·5^{n/2}`。 -/
theorem Delta5_bound (n : ℕ) (hn : 1 ≤ n) :
    |(Delta5 n : ℝ)| ≤ 13 / (4 * n) * Real.sqrt ((5 : ℝ) ^ n) := by
  set R : ℤ := ∑ d ∈ n.divisors.erase n, (d : ℤ) * Sdeg d (n / d) with hRdef
  have hdec : (BZ5 n : ℝ) = n * (Delta5 n : ℝ) + (R : ℝ) := by
    rw [BZ5_eq_self_add n hn, hRdef]
    push_cast
    ring
  have hB := abs_BZ5_le n hn
  have hRem : |(R : ℝ)| ≤ (5 / 4) * Real.sqrt ((5 : ℝ) ^ n) := remainder_bound n hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmain : (n : ℝ) * |(Delta5 n : ℝ)| ≤ 13 / 4 * Real.sqrt ((5 : ℝ) ^ n) := by
    have h1 : (n : ℝ) * |(Delta5 n : ℝ)| = |(n : ℝ) * (Delta5 n : ℝ)| := by
      rw [abs_mul, abs_of_nonneg hn0]
    have h2 : (n : ℝ) * (Delta5 n : ℝ) = (BZ5 n : ℝ) - (R : ℝ) := by
      rw [hdec]; ring
    rw [h1, h2]
    calc |(BZ5 n : ℝ) - (R : ℝ)| ≤ |(BZ5 n : ℝ)| + |(R : ℝ)| := by
          rw [sub_eq_add_neg, ← abs_neg (R : ℝ)]
          exact abs_add_le _ _
      _ ≤ 2 * Real.sqrt ((5 : ℝ) ^ n) + (5 / 4) * Real.sqrt ((5 : ℝ) ^ n) :=
          add_le_add hB hRem
      _ = 13 / 4 * Real.sqrt ((5 : ℝ) ^ n) := by ring
  have hfinal : 13 / (4 * n) * Real.sqrt ((5 : ℝ) ^ n)
      = (13 / 4 * Real.sqrt ((5 : ℝ) ^ n)) / n := by
    field_simp
  rw [hfinal]
  exact (le_div_iff₀ hnpos).mpr (by rw [mul_comm]; exact hmain)

/-! ## 回归检查 -/

theorem chi5Z_linear (t : ZMod 5) : chi5Z (X - C t) = lin5 t := by
  have h := chi5M_linear t
  rw [chi5M_eq_chi5Z] at h
  exact_mod_cast h

theorem irrMonicFinset_one : irrMonicFinset 1 = monicFinset 1 := by
  classical
  rw [irrMonicFinset, Finset.filter_true_of_mem]
  intro P hP
  obtain ⟨hm, hd⟩ := mem_monicFinset.mp hP
  rw [show P = X - C (-(P.coeff 0)) from by
    rw [eq_monicOfG P 1 hm hd]
    simp [monicOfG, Fin.sum_univ_one]]
  exact irreducible_X_sub_C _

/-- 一次素位的平方项和：`Σ_{deg 1} χ² = 2`。 -/
theorem Sdeg_one_two : Sdeg 1 2 = 2 := by
  classical
  have hstep : ∀ a : Fin 1 → ZMod 5, chi5Z (monicOfG 1 a) ^ 2 = (lin5 (-(a 0))) ^ 2 := by
    intro a
    rw [show monicOfG 1 a = X - C (-(a 0)) from by simp [monicOfG, Fin.sum_univ_one],
      chi5Z_linear]
  rw [Sdeg, irrMonicFinset_one, monicFinset,
    Finset.sum_image (fun a _ b _ h => monicOfG_injective 1 h),
    Finset.sum_congr rfl (fun a _ => hstep a)]
  let e : (Fin 1 → ZMod 5) ≃ ZMod 5 :=
    { toFun := fun a => -(a 0)
      invFun := fun t => fun _ => -t
      left_inv := by
        intro a
        funext i
        fin_cases i
        simp
      right_inv := by
        intro t
        simp }
  rw [Fintype.sum_equiv e (fun a => (lin5 (-(a 0))) ^ 2) (fun t => (lin5 t) ^ 2)
    (fun a => rfl)]
  exact linSqSum5_eq

/-- `Δ_2 = 2`。 -/
theorem Delta5_two : Delta5 2 = 2 := by
  have h := BZ5_eq_self_add 2 (by norm_num)
  have herase : (2 : ℕ).divisors.erase 2 = {1} := by decide
  rw [herase, Finset.sum_singleton] at h
  norm_num at h
  rw [BZ5_two, Sdeg_one_two] at h
  linarith

/-- 回归：`B_2 = 2·Δ_2 + 2`。 -/
theorem BZ5_two_regression : BZ5 2 = 2 * Delta5 2 + 2 := by
  rw [BZ5_two, Delta5_two]
  norm_num

end FormalDerivativeRiemann
