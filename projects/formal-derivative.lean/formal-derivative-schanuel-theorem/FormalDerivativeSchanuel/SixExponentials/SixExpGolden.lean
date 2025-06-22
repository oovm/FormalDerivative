import FormalDerivativeSchanuel.SixExponentials.SixExpNumberField
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# 六指数定理：黄金比应用（基础部分）

第三十九个逻辑块：为蓝图第 4 节的黄金比应用准备 `φ = (1+√5)/2` 的初等性质。

* `phi_sq`：`φ² = φ + 1`；
* `one_lt_phi`：`1 < φ`；
* `irrational_phi`：`φ` 无理；
* `phi_pow_eq`：`φⁿ = u + v·φ`（`u v : ℕ`），且 `n ≥ 1` 时 `v ≥ 1`；
* `phi_zpow_irrational`：`φ` 的非零整数幂无理；
* `two_zpow_three_zpow_eq_one`：`2^A·3^C = 1`（`A C : ℤ`）迫使 `A = C = 0`。

这些是 `2, φ, 3` 乘法独立的全部输入，也是蓝图第 4.1 步用 `ℚ(√5)` 范数
（`N(2)=4, N(φ)=-1, N(3)=9`）想表达的同一结论。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 黄金比 `φ = (1+√5)/2`。 -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- `φ² = φ + 1`。 -/
theorem phi_sq : phi ^ 2 = phi + 1 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [phi]
  nlinarith

/-- `φ > 0`。 -/
theorem phi_pos : 0 < phi := by
  rw [phi]
  have h := Real.sqrt_nonneg 5
  linarith

/-- `φ > 1`。 -/
theorem one_lt_phi : 1 < phi := by
  rw [phi]
  have h5 : (1 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  linarith

/-- `φ` 无理。 -/
theorem irrational_phi : Irrational phi := by
  rintro ⟨q, hq⟩
  have h5 : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by decide)
  apply h5
  refine ⟨2 * q - 1, ?_⟩
  have hcast : ((2 * q - 1 : ℚ) : ℝ) = 2 * (q : ℝ) - 1 := by push_cast; ring
  rw [hcast, hq, phi]
  field_simp
  ring

/-- `φⁿ = u + v·φ`，且 `n ≥ 1` 时系数 `v ≥ 1`。 -/
theorem phi_pow_eq (n : ℕ) :
    ∃ u v : ℕ, phi ^ n = (u : ℝ) + (v : ℝ) * phi ∧ (1 ≤ n → 1 ≤ v) := by
  induction n with
  | zero => exact ⟨1, 0, by simp, by omega⟩
  | succ n ih =>
    obtain ⟨u, v, huv, hv⟩ := ih
    refine ⟨v, u + v, ?_, ?_⟩
    · rw [pow_succ, huv]
      have hsq := phi_sq
      push_cast
      nlinarith [hsq]
    · intro _
      have h1 : 1 ≤ u + v := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simp only [pow_zero] at huv
          have hv0 : v = 0 := by
            by_contra hvne
            have h1 : (1 : ℝ) ≤ v := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hvne
            nlinarith [one_lt_phi, phi_pos]
          subst hv0
          have hu : ((u : ℕ) : ℝ) = 1 := by simpa using huv.symm
          have hu' : u = 1 := by exact_mod_cast hu
          omega
        · have := hv hn
          omega
      exact h1

/-- `φ` 的正整数幂无理。 -/
theorem phi_pow_irrational {n : ℕ} (hn : 1 ≤ n) : Irrational (phi ^ n) := by
  obtain ⟨u, v, huv, hv⟩ := phi_pow_eq n
  have hv1 : 1 ≤ v := hv hn
  rintro ⟨q, hq⟩
  apply irrational_phi
  refine ⟨(q - u) / v, ?_⟩
  have hv0 : ((v : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
    exact this.ne'
  have hq' : (q : ℝ) = (u : ℝ) + (v : ℝ) * phi := by rw [hq, huv]
  push_cast
  rw [div_eq_iff hv0]
  linarith

/-- `φ` 的非零整数幂无理。 -/
theorem phi_zpow_irrational {b : ℤ} (hb : b ≠ 0) : Irrational (phi ^ b) := by
  rcases Int.eq_nat_or_neg b with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]
    exact phi_pow_irrational (by omega)
  · rw [zpow_neg, zpow_natCast]
    have hn : 1 ≤ n := by omega
    have hinv : Irrational ((phi ^ n)⁻¹) := by
      rintro ⟨q, hq⟩
      apply phi_pow_irrational hn
      refine ⟨q⁻¹, ?_⟩
      push_cast
      rw [hq, inv_inv]
    simpa using hinv

/-- `2^a ≠ 3^c`（非平凡情形）。 -/
theorem two_pow_ne_three_pow {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    (2 : ℕ) ^ a ≠ 3 ^ c := by
  intro h
  have hcop : Nat.Coprime (2 ^ a) (3 ^ c) := (by norm_num : Nat.Coprime 2 3).pow a c
  have hdvd : 2 ^ a ∣ 3 ^ c := h ▸ dvd_rfl
  have h1 : 2 ^ a ∣ Nat.gcd (2 ^ a) (3 ^ c) := Nat.dvd_gcd dvd_rfl hdvd
  rw [hcop] at h1
  have hone : 2 ^ a = 1 := Nat.dvd_one.mp h1
  have hgt : 1 < 2 ^ a := by
    have h1 : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    norm_num at h1 ⊢
    linarith
  linarith

/-- 从 `2^a·3^c = 1`（`a c : ℕ`）读出 `a = c = 0`。 -/
theorem two_pow_three_pow_eq_one {a c : ℕ} (h : (2 : ℕ) ^ a * 3 ^ c = 1) :
    a = 0 ∧ c = 0 := by
  have ha0 : a = 0 := by
    have h1 : 2 ^ a ∣ (1 : ℕ) := by rw [← h]; exact dvd_mul_right _ _
    have h2 : 2 ^ a = 1 := Nat.dvd_one.mp h1
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · exact h0
    · exfalso
      have hgt : 1 < 2 ^ a :=
        Nat.one_lt_pow (Nat.pos_iff_ne_zero.mp hpos) (by norm_num : 1 < 2)
      omega
  have hc0 : c = 0 := by
    have h1 : 3 ^ c ∣ (1 : ℕ) := by rw [← h]; exact dvd_mul_left _ _
    have h2 : 3 ^ c = 1 := Nat.dvd_one.mp h1
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · exact h0
    · exfalso
      have hgt : 1 < 3 ^ c :=
        Nat.one_lt_pow (Nat.pos_iff_ne_zero.mp hpos) (by norm_num : 1 < 3)
      omega
  exact ⟨ha0, hc0⟩

/-- 把 `(2 : ℚ)^a = (3 : ℚ)^c` 转成自然数等式。 -/
theorem two_pow_eq_three_pow_of_rat {a c : ℕ} (h : (2 : ℚ) ^ a = (3 : ℚ) ^ c) :
    (2 : ℕ) ^ a = 3 ^ c := by
  have hq : (((2 : ℕ) ^ a : ℕ) : ℚ) = ((3 : ℕ) ^ c : ℚ) := by push_cast; exact h
  exact_mod_cast hq

/-- `2^A·3^C = 1`（`A C : ℤ`）迫使 `A = C = 0`。 -/
theorem two_zpow_three_zpow_eq_one {A C : ℤ} (h : (2 : ℚ) ^ A * (3 : ℚ) ^ C = 1) :
    A = 0 ∧ C = 0 := by
  rcases Int.eq_nat_or_neg A with ⟨a, rfl | rfl⟩ <;>
    rcases Int.eq_nat_or_neg C with ⟨c, rfl | rfl⟩
  · -- `A = a`、`C = c`
    rw [zpow_natCast, zpow_natCast] at h
    have hnat : (2 : ℕ) ^ a * 3 ^ c = 1 := by
      have hq : (((2 : ℕ) ^ a * 3 ^ c : ℕ) : ℚ) = 1 := by push_cast; exact h
      exact_mod_cast hq
    obtain ⟨ha0, hc0⟩ := two_pow_three_pow_eq_one hnat
    subst ha0 hc0
    exact ⟨rfl, rfl⟩
  · -- `A = a`、`C = -c`
    rw [zpow_natCast, zpow_neg, zpow_natCast] at h
    have h3c : (3 : ℚ) ^ c ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (2 : ℚ) ^ a = (3 : ℚ) ^ c := by
      field_simp at h ⊢
      linarith [h]
    rcases Nat.eq_zero_or_pos c with hc0 | hc0
    · subst hc0
      simp only [pow_zero, mul_one] at h2
      have hnat : (2 : ℕ) ^ a = 1 * 1 := by
        have hq : (((2 : ℕ) ^ a : ℕ) : ℚ) = 1 := by push_cast; exact h2
        exact_mod_cast hq
      have ha0 : a = 0 := by
        rcases Nat.eq_zero_or_pos a with h0 | hpos
        · exact h0
        · exfalso
          have hgt : 1 < 2 ^ a :=
            Nat.one_lt_pow (Nat.pos_iff_ne_zero.mp hpos) (by norm_num : 1 < 2)
          linarith
      subst ha0
      exact ⟨rfl, by norm_num⟩
    · rcases Nat.eq_zero_or_pos a with ha0 | ha0
      · subst ha0
        simp only [pow_zero] at h2
        have hnat : (3 : ℕ) ^ c = 1 := by
          have hq : (((3 : ℕ) ^ c : ℕ) : ℚ) = 1 := by push_cast; exact h2.symm
          exact_mod_cast hq
        have hgt : 1 < 3 ^ c :=
          Nat.one_lt_pow (Nat.pos_iff_ne_zero.mp hc0) (by norm_num : 1 < 3)
        omega
      · have hnat := two_pow_eq_three_pow_of_rat h2
        exact absurd hnat
          (two_pow_ne_three_pow (Nat.succ_le_of_lt ha0) (Nat.succ_le_of_lt hc0))
  · -- `A = -a`、`C = c`
    rw [zpow_neg, zpow_natCast, zpow_natCast] at h
    have h2 : (3 : ℚ) ^ c = (2 : ℚ) ^ a := by
      field_simp at h ⊢
      linarith [h]
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · subst ha0
      simp only [pow_zero, one_mul] at h2
      have hnat : (3 : ℕ) ^ c = 1 := by
        have hq : (((3 : ℕ) ^ c : ℕ) : ℚ) = 1 := by push_cast; exact h2
        exact_mod_cast hq
      have hc0 : c = 0 := by
        rcases Nat.eq_zero_or_pos c with h0 | hpos
        · exact h0
        · exfalso
          have hgt : 1 < 3 ^ c :=
            Nat.one_lt_pow (Nat.pos_iff_ne_zero.mp hpos) (by norm_num : 1 < 3)
          linarith
      subst hc0
      exact ⟨by norm_num, rfl⟩
    · rcases Nat.eq_zero_or_pos c with hc0 | hc0
      · subst hc0
        simp only [pow_zero] at h2
        have hnat : (2 : ℕ) ^ a = 1 := by
          have hq : (((2 : ℕ) ^ a : ℕ) : ℚ) = 1 := by push_cast; exact h2.symm
          exact_mod_cast hq
        have hgt : 1 < 2 ^ a :=
          Nat.one_lt_pow (Nat.pos_iff_ne_zero.mp ha0) (by norm_num : 1 < 2)
        omega
      · have hnat := two_pow_eq_three_pow_of_rat h2.symm
        exact absurd hnat
          (two_pow_ne_three_pow (Nat.succ_le_of_lt ha0) (Nat.succ_le_of_lt hc0))
  · -- `A = -a`、`C = -c`
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at h
    have hnat : (2 : ℕ) ^ a * 3 ^ c = 1 := by
      have hq : (2 : ℚ) ^ a * (3 : ℚ) ^ c = 1 := by
        field_simp at h ⊢
        linarith [h]
      have hcast : (((2 : ℕ) ^ a * 3 ^ c : ℕ) : ℚ) = 1 := by push_cast; exact hq
      exact_mod_cast hcast
    obtain ⟨ha0, hc0⟩ := two_pow_three_pow_eq_one hnat
    subst ha0 hc0
    exact ⟨by norm_num, by norm_num⟩

/-- `2^A·φ^B·3^C = 1`（`A B C : ℤ`）迫使 `A = B = C = 0`。 -/
theorem two_phi_three_mul_indep {A B C : ℤ}
    (h : (2 : ℝ) ^ A * phi ^ B * (3 : ℝ) ^ C = 1) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have hB : B = 0 := by
    by_contra hBne
    have hX : (2 : ℝ) ^ A * (3 : ℝ) ^ C ≠ 0 := by
      refine mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num))
    have h1 : phi ^ B = ((2 : ℝ) ^ A * (3 : ℝ) ^ C)⁻¹ := by
      field_simp
      nlinarith [h]
    have hrat : ∃ q : ℚ, (q : ℝ) = phi ^ B := by
      refine ⟨((2 : ℚ) ^ A * (3 : ℚ) ^ C)⁻¹, ?_⟩
      have hcast : ((((2 : ℚ) ^ A * (3 : ℚ) ^ C)⁻¹ : ℚ) : ℝ) =
          ((2 : ℝ) ^ A * (3 : ℝ) ^ C)⁻¹ := by
        push_cast
        ring
      rw [hcast, h1]
    exact phi_zpow_irrational hBne hrat
  have hAC : (2 : ℚ) ^ A * (3 : ℚ) ^ C = 1 := by
    have hR : (2 : ℝ) ^ A * (3 : ℝ) ^ C = 1 := by
      simpa [hB] using h
    have hcast : ((((2 : ℚ) ^ A * (3 : ℚ) ^ C : ℚ)) : ℝ) = 1 := by
      push_cast
      exact hR
    exact_mod_cast hcast
  obtain ⟨hA, hC⟩ := two_zpow_three_zpow_eq_one hAC
  exact ⟨hA, hB, hC⟩

/-- `exp (n log x) = x^n`（`n : ℤ`）。 -/
theorem exp_int_mul_log {x : ℝ} (hx : 0 < x) (n : ℤ) :
    Real.exp ((n : ℝ) * Real.log x) = x ^ n := by
  rw [mul_comm, ← Real.rpow_def_of_pos hx, Real.rpow_intCast]

/-- 有理数乘上自己的分母等于分子。 -/
theorem rat_mul_den (q : ℚ) : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
  have h1 := congrArg (fun t : ℚ => (t : ℝ)) (Rat.num_div_den q)
  push_cast at h1
  have h2 : ((q.den : ℕ) : ℝ) ≠ 0 := by
    have := q.den_pos
    exact_mod_cast this.ne'
  field_simp at h1
  linarith

/-- `log 2, log φ, log 3` 在 `ℚ` 上线性无关。 -/
theorem log_two_phi_three_indep {a b c : ℚ}
    (h : (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log phi +
      (c : ℝ) * Real.log 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  set A : ℤ := a.num * (b.den * c.den) with hAdef
  set B : ℤ := b.num * (a.den * c.den) with hBdef
  set C : ℤ := c.num * (a.den * b.den) with hCdef
  set D : ℝ := (a.den : ℝ) * (b.den : ℝ) * (c.den : ℝ) with hDdef
  have hDne : D ≠ 0 := by
    have h1 : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos
    have h2 : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast b.den_pos
    have h3 : (0 : ℝ) < (c.den : ℝ) := by exact_mod_cast c.den_pos
    rw [hDdef]
    positivity
  have hcoefA : (a : ℝ) * D = (A : ℝ) := by
    have ha := rat_mul_den a
    calc (a : ℝ) * D
        = ((a : ℝ) * (a.den : ℝ)) * ((b.den : ℝ) * (c.den : ℝ)) := by
          rw [hDdef]; ring
      _ = (a.num : ℝ) * ((b.den : ℝ) * (c.den : ℝ)) := by rw [ha]
      _ = (A : ℝ) := by
          rw [hAdef]
          push_cast
          ring
  have hcoefB : (b : ℝ) * D = (B : ℝ) := by
    have hb := rat_mul_den b
    calc (b : ℝ) * D
        = ((b : ℝ) * (b.den : ℝ)) * ((a.den : ℝ) * (c.den : ℝ)) := by
          rw [hDdef]; ring
      _ = (b.num : ℝ) * ((a.den : ℝ) * (c.den : ℝ)) := by rw [hb]
      _ = (B : ℝ) := by
          rw [hBdef]
          push_cast
          ring
  have hcoefC : (c : ℝ) * D = (C : ℝ) := by
    have hc := rat_mul_den c
    calc (c : ℝ) * D
        = ((c : ℝ) * (c.den : ℝ)) * ((a.den : ℝ) * (b.den : ℝ)) := by
          rw [hDdef]; ring
      _ = (c.num : ℝ) * ((a.den : ℝ) * (b.den : ℝ)) := by rw [hc]
      _ = (C : ℝ) := by
          rw [hCdef]
          push_cast
          ring
  have h' : (A : ℝ) * Real.log 2 + (B : ℝ) * Real.log phi +
      (C : ℝ) * Real.log 3 = 0 := by
    have hmul : D * ((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log phi +
        (c : ℝ) * Real.log 3) = 0 := by
      rw [h]
      ring
    calc (A : ℝ) * Real.log 2 + (B : ℝ) * Real.log phi + (C : ℝ) * Real.log 3
        = D * ((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log phi +
            (c : ℝ) * Real.log 3) := by
          rw [← hcoefA, ← hcoefB, ← hcoefC]
          ring
      _ = 0 := hmul
  have hexp : (2 : ℝ) ^ A * phi ^ B * (3 : ℝ) ^ C = 1 := by
    have h1 : Real.exp ((A : ℝ) * Real.log 2 + (B : ℝ) * Real.log phi +
        (C : ℝ) * Real.log 3) = 1 := by
      rw [h']
      simp
    rwa [Real.exp_add, Real.exp_add, exp_int_mul_log (by norm_num) A,
      exp_int_mul_log phi_pos B, exp_int_mul_log (by norm_num) C] at h1
  obtain ⟨hA0, hB0, hC0⟩ := two_phi_three_mul_indep hexp
  have ha0 : a = 0 := by
    have h2 : (a : ℝ) * D = 0 := by rw [hcoefA, hA0]; simp
    have h3 : (a : ℝ) = 0 := (mul_eq_zero.mp h2).resolve_right hDne
    exact_mod_cast h3
  have hb0 : b = 0 := by
    have h2 : (b : ℝ) * D = 0 := by rw [hcoefB, hB0]; simp
    have h3 : (b : ℝ) = 0 := (mul_eq_zero.mp h2).resolve_right hDne
    exact_mod_cast h3
  have hc0 : c = 0 := by
    have h2 : (c : ℝ) * D = 0 := by rw [hcoefC, hC0]; simp
    have h3 : (c : ℝ) = 0 := (mul_eq_zero.mp h2).resolve_right hDne
    exact_mod_cast h3
  exact ⟨ha0, hb0, hc0⟩

/-- `φ` 在 `ℚ` 上代数（`X² - X - 1` 的根）。 -/
theorem isAlgebraic_phi : IsAlgebraic ℚ phi := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X - 1, ?_, ?_⟩
  · intro hzero
    have h2 : (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℚ).eval 0 = -1 := by
      simp
    rw [hzero] at h2
    simp at h2
  · simp [phi_sq]

/-- 频率向量 `(1, τ)`。 -/
noncomputable def xVec : Fin 2 → ℝ :=
  fun i => if i = (0 : Fin 2) then 1 else Real.log phi / Real.log 2

/-- 节点向量 `(log 2, log φ, log 3)`。 -/
noncomputable def yVec : Fin 3 → ℝ :=
  fun j => if j = (0 : Fin 3) then Real.log 2
    else if j = (1 : Fin 3) then Real.log phi else Real.log 3

theorem xVec_zero : xVec 0 = 1 := by simp [xVec]
theorem xVec_one : xVec 1 = Real.log phi / Real.log 2 := by simp [xVec]
theorem yVec_zero : yVec 0 = Real.log 2 := by simp [yVec]
theorem yVec_one : yVec 1 = Real.log phi := by simp [yVec]
theorem yVec_two : yVec 2 = Real.log 3 := by simp [yVec]

/-- `1` 与 `τ` 在 `ℚ` 上线性无关。 -/
theorem ratIndep_two_one_tau : RatIndep2 xVec := by
  intro a b hab
  rw [xVec_zero, xVec_one] at hab
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  by_cases hb : b = 0
  · subst hb
    have ha : (a : ℝ) = 0 := by simpa using hab
    exact ⟨by exact_mod_cast ha, rfl⟩
  · exfalso
    have hphi : Real.log phi = (-(a : ℝ) / (b : ℝ)) * Real.log 2 := by
      have h1 : (b : ℝ) * (Real.log phi / Real.log 2) = -(a : ℝ) := by linarith [hab]
      field_simp at h1 ⊢
      linarith [h1]
    have hzero : ((a / b : ℚ) : ℝ) * Real.log 2 + 1 * Real.log phi +
        0 * Real.log 3 = 0 := by
      push_cast
      rw [hphi]
      ring
    obtain ⟨-, h1, -⟩ := log_two_phi_three_indep (a := a / b) (b := 1) (c := 0) hzero
    norm_num at h1

/-- `log 2, log φ, log 3` 在 `ℚ` 上线性无关（三元形式）。 -/
theorem ratIndep_three_logs : RatIndep3 yVec := by
  intro a b c habc
  rw [yVec_zero, yVec_one, yVec_two] at habc
  exact log_two_phi_three_indep habc

/-- **黄金比应用**：`τ = log φ / log 2` 时 `φ^τ` 与 `3^τ` 至少一个超越。 -/
theorem golden_ratio_transcendental :
    Transcendental ℚ (phi ^ (Real.log phi / Real.log 2)) ∨
      Transcendental ℚ ((3 : ℝ) ^ (Real.log phi / Real.log 2)) := by
  have hmain := six_exponentials (x := xVec) (y := yVec)
    ratIndep_two_one_tau ratIndep_three_logs
  obtain ⟨i, j, hij⟩ := hmain
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exfalso
    rw [xVec_zero, yVec_zero, one_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)] at hij
    exact hij (isAlgebraic_natCast 2)
  · exfalso
    rw [xVec_zero, yVec_one, one_mul, Real.exp_log phi_pos] at hij
    exact hij isAlgebraic_phi
  · exfalso
    rw [xVec_zero, yVec_two, one_mul, Real.exp_log (by norm_num : (0:ℝ) < 3)] at hij
    exact hij (isAlgebraic_natCast 3)
  · exfalso
    rw [xVec_one, yVec_zero, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne',
      Real.exp_log phi_pos] at hij
    exact hij isAlgebraic_phi
  · left
    rw [xVec_one, yVec_one, mul_comm, ← Real.rpow_def_of_pos phi_pos] at hij
    exact hij
  · right
    rw [xVec_one, yVec_two, mul_comm,
      ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3)] at hij
    exact hij

end SixExponentials
end FormalDerivativeSchanuel
