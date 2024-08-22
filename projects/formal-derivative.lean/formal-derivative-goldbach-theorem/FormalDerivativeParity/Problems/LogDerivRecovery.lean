import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.CharP.Basic

/-!
# 从形式对数导数恢复 Euler 因子

在形式幂级数上取 Euler 导子 `E = T d/dT`，归一化因子 `A`（常数项 `1`）的
读数为 `G(A) = E(A) / A`。比较 `E(A) = G·A` 的系数得递推
`n aₙ = Σ_{j=1}^n gⱼ a_{n−j}`，`a₀ = 1`。本模块证明三件事：

1. **正向恢复**：在 `CharZero` 域上，读数唯一确定归一化因子
   （`logDeriv` 在归一化级数上单射）；
2. **整性障碍**：`G = T` 在 `ℤ⟦T⟧` 上无归一化整解（递推被迫取 `a₂ = 1/2`）；
3. **歧义的完整刻画**：在特征 `p` 域上，`E(C) = 0` 当且仅当 `C` 只含
   `T^p` 的幂次；两个归一化因子读数相同当且仅当它们的比属于
   `1 + T^p·F[[T^p]]`。具体地 `A` 与 `A·(1 + T^p)` 读数完全相同。

全程不要求收敛，不依赖算术 F₁ 的存在。
-/

namespace FormalDerivativeParity

open PowerSeries

/-- Euler 导子 `E = T d/dT`（写成 `(d/dT)·T` 以便系数引理直接命中）。 -/
noncomputable def eulerHasse {R : Type*} [CommSemiring R] (A : R⟦X⟧) : R⟦X⟧ :=
  derivative A * X

/-- `E` 的系数读数：`coeff n (E A) = n • aₙ`。 -/
theorem coeff_eulerHasse {R : Type*} [CommRing R] (A : R⟦X⟧) (n : ℕ) :
    coeff n (eulerHasse A) = (n : R) * coeff n A := by
  unfold eulerHasse
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, zero_mul]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show (X : R⟦X⟧) = X ^ 1 from (pow_one X).symm, coeff_mul_X_pow, coeff_derivative,
      Nat.cast_add, Nat.cast_one]
    ring

/-- `E` 满足乘积法则。 -/
theorem eulerHasse_mul {R : Type*} [CommRing R] (A B : R⟦X⟧) :
    eulerHasse (A * B) = eulerHasse A * B + A * eulerHasse B := by
  have hd : derivative (A * B) = A * derivative B + B * derivative A := by
    have := Derivation.leibniz derivative A B
    simp only [Algebra.smul_def] at this
    exact this
  unfold eulerHasse
  rw [hd]
  ring

/-- 形式对数导数读数 `G(A) = E(A) / A`。 -/
noncomputable def logDeriv {R : Type*} [Field R] (A : R⟦X⟧) : R⟦X⟧ :=
  eulerHasse A * A⁻¹

/-- 递推恒等式：`E(A) = G·A` 的系数形式。 -/
theorem eulerHasse_eq_mul {R : Type*} [CommRing R] {A G : R⟦X⟧}
    (h : eulerHasse A = G * A) (n : ℕ) :
    (n : R) * coeff n A = ∑ x ∈ Finset.antidiagonal n, coeff x.1 G * coeff x.2 A := by
  have := congrArg (coeff n) h
  rwa [coeff_eulerHasse, coeff_mul] at this

/-- `E(C) = 0` 时读数为零。 -/
theorem logDeriv_eq_zero {R : Type*} [Field R] {C : R⟦X⟧} (hE : eulerHasse C = 0) :
    logDeriv C = 0 := by
  unfold logDeriv
  rw [hE, zero_mul]

/-- 乘积的读数等于读数之和。 -/
theorem logDeriv_mul {R : Type*} [Field R] (A C : R⟦X⟧)
    (hA : constantCoeff A ≠ 0) (hC : constantCoeff C ≠ 0) :
    logDeriv (A * C) = logDeriv A + logDeriv C := by
  unfold logDeriv
  rw [eulerHasse_mul, add_mul, PowerSeries.mul_inv_rev]
  have h1 : C * C⁻¹ = (1 : R⟦X⟧) := PowerSeries.mul_inv_cancel C hC
  have h2 : A * A⁻¹ = (1 : R⟦X⟧) := PowerSeries.mul_inv_cancel A hA
  rw [show eulerHasse A * C * (C⁻¹ * A⁻¹) = eulerHasse A * A⁻¹ * (C * C⁻¹) from by ring,
    h1, mul_one]
  rw [show A * eulerHasse C * (C⁻¹ * A⁻¹) = eulerHasse C * C⁻¹ * (A * A⁻¹) from by ring,
    h2, mul_one]

section CharZeroRecovery

variable {F : Type*} [Field F] [CharZero F]

/-- 特征零域上 `E(C) = 0` 恰为常数级数。 -/
theorem eulerHasse_eq_zero_iff {φ : F⟦X⟧} :
    eulerHasse φ = 0 ↔ ∃ c : F, φ = C c := by
  constructor
  · intro hE
    refine ⟨coeff 0 φ, PowerSeries.ext fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_C]
      simp
    · have hc : coeff n (eulerHasse φ) = 0 := by rw [hE]; simp
      rw [coeff_eulerHasse, mul_eq_zero] at hc
      have hnF : (n : F) ≠ 0 := by
        intro hz
        rw [Nat.cast_eq_zero] at hz
        omega
      rw [hc.resolve_left hnF, coeff_C]
      simp [hn.ne']
  · rintro ⟨c, rfl⟩
    apply PowerSeries.ext
    intro n
    rw [coeff_eulerHasse, coeff_C]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [if_neg hn.ne', mul_zero]
      exact ((coeff n).map_zero).symm

/-- **正向恢复**：归一化级数在特征零域上由对数导数读数唯一确定。 -/
theorem logDeriv_inj {A B : F⟦X⟧} (hA : coeff 0 A = 1) (hB : coeff 0 B = 1)
    (hG : logDeriv A = logDeriv B) : A = B := by
  have hcA : constantCoeff A = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hA]
  have hcB : constantCoeff B = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hB]
  have ha0 : constantCoeff A ≠ 0 := by rw [hcA]; exact one_ne_zero
  have hb0 : constantCoeff B ≠ 0 := by rw [hcB]; exact one_ne_zero
  have hBinv : constantCoeff (B⁻¹) = 1 := by
    rw [constantCoeff_inv, hcB, inv_one]
  have hGA : eulerHasse A = logDeriv A * A := by
    unfold logDeriv
    rw [mul_assoc, PowerSeries.inv_mul_cancel A ha0, mul_one]
  have hGB : eulerHasse B = logDeriv B * B := by
    unfold logDeriv
    rw [mul_assoc, PowerSeries.inv_mul_cancel B hb0, mul_one]
  have hAinv : eulerHasse (B⁻¹) = -(B⁻¹) ^ 2 * eulerHasse B := by
    unfold eulerHasse
    rw [derivative_inv']
    ring
  have hE : eulerHasse (A * B⁻¹) = 0 := by
    calc eulerHasse (A * B⁻¹)
        = eulerHasse A * B⁻¹ + A * eulerHasse (B⁻¹) := eulerHasse_mul A B⁻¹
      _ = (logDeriv A * A) * B⁻¹ + A * (-(B⁻¹) ^ 2 * (logDeriv B * B)) := by
        rw [hAinv, hGA, hGB]
      _ = 0 := by
        rw [hG]
        have h2 : B⁻¹ * B = (1 : F⟦X⟧) := PowerSeries.inv_mul_cancel B hb0
        have hB2 : (B⁻¹ : F⟦X⟧) ^ 2 * B = B⁻¹ := by
          rw [pow_two, mul_assoc, h2, mul_one]
        rw [show (logDeriv B * A) * B⁻¹ = logDeriv B * (A * B⁻¹) from mul_assoc _ _ _]
        rw [show A * (-(B⁻¹) ^ 2 * (logDeriv B * B))
            = -(logDeriv B * (A * ((B⁻¹) ^ 2 * B))) from by ring, hB2]
        ring
  obtain ⟨c, hc⟩ := eulerHasse_eq_zero_iff.mp hE
  have hc1 : c = 1 := by
    have h0 : coeff 0 (A * B⁻¹) = 1 := by
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff.map_mul, hcA, hBinv, mul_one]
    rw [hc] at h0
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_C] at h0
    exact h0
  have h1 : A * B⁻¹ = 1 := by rw [hc, hc1]; simp
  calc A = A * (B⁻¹ * B) := by rw [PowerSeries.inv_mul_cancel B hb0, mul_one]
    _ = (A * B⁻¹) * B := (mul_assoc A B⁻¹ B).symm
    _ = 1 * B := by rw [h1]
    _ = B := one_mul B

end CharZeroRecovery

section IntegralityObstruction

/-- **整性障碍**：`G = T` 在 `ℤ⟦T⟧` 上无归一化整解。
递推给出 `a₁ = 1`、`2 a₂ = a₁`，被迫 `a₂ = 1/2`。 -/
theorem no_integral_logDeriv_X :
    ¬ ∃ A : PowerSeries ℤ, coeff 0 A = 1 ∧ eulerHasse A = X * A := by
  intro ⟨A, h0, hE⟩
  have hX1 : coeff (1 : ℕ) (X * A) = coeff 0 A := by
    rw [X_mul, show (X : PowerSeries ℤ) = X ^ 1 from (pow_one _).symm]
    exact coeff_mul_X_pow A 1 0
  have hX2 : coeff (2 : ℕ) (X * A) = coeff 1 A := by
    rw [X_mul, show (X : PowerSeries ℤ) = X ^ 1 from (pow_one _).symm]
    exact coeff_mul_X_pow A 1 1
  have h1 : (1 : ℤ) * coeff 1 A = coeff 0 A := by
    have := congrArg (coeff 1) hE
    rwa [coeff_eulerHasse, hX1] at this
  have h2 : (2 : ℤ) * coeff 2 A = coeff 1 A := by
    have := congrArg (coeff 2) hE
    rwa [coeff_eulerHasse, hX2] at this
  have a1 : coeff 1 A = 1 := calc
    coeff 1 A = 1 * coeff 1 A := (one_mul _).symm
    _ = coeff 0 A := h1
    _ = 1 := h0
  rw [a1] at h2
  omega

end IntegralityObstruction

section CharPAmbiguity

variable {F : Type*} [Field F] {p : ℕ} [CharP F p]

/-- 特征 `p` 域上 `E(C) = 0` 的完整刻画：`C` 只含 `T^p` 的幂次。 -/
theorem eulerHasse_eq_zero_iff_pow_char {φ : F⟦X⟧} :
    eulerHasse φ = 0 ↔ ∀ n, p ∣ n ∨ coeff n φ = 0 := by
  constructor
  · intro hE n
    have hc : coeff n (eulerHasse φ) = 0 := by rw [hE]; simp
    rw [coeff_eulerHasse, mul_eq_zero] at hc
    rcases hc with h | h
    · left
      exact (CharP.cast_eq_zero_iff F p n).mp h
    · right; exact h
  · intro h
    apply PowerSeries.ext
    intro n
    rw [coeff_eulerHasse]
    rcases h n with hpd | hcn
    · rw [(CharP.cast_eq_zero_iff F p n).mpr hpd, zero_mul]
      exact ((coeff n).map_zero).symm
    · rw [hcn, mul_zero]
      exact ((coeff n).map_zero).symm

/-- `1 + T ^ p`（`p` 为特征）被 `E` 完全看不见。 -/
theorem eulerHasse_one_add_X_pow_char [Fact p.Prime] :
    eulerHasse (1 + X ^ p : F⟦X⟧) = 0 := by
  refine eulerHasse_eq_zero_iff_pow_char.mpr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left; exact Nat.dvd_zero p
  · by_cases hnp : n = p
    · left; rw [hnp]
    · right
      rw [(coeff n).map_add, coeff_one, coeff_X_pow, if_neg hn.ne', if_neg hnp]
      simp

/-- `1 + T ^ p ≠ 1`：歧义非平凡。 -/
theorem one_add_X_pow_char_ne_one [Fact p.Prime] :
    (1 + X ^ p : F⟦X⟧) ≠ 1 := by
  intro h
  have hp0 : p ≠ 0 := Nat.Prime.ne_zero Fact.out
  have := congrArg (coeff p) h
  rw [(coeff p).map_add, coeff_one, coeff_X_pow_self, if_neg hp0] at this
  simp only [zero_add] at this
  exact one_ne_zero this

/-- **歧义构造**：`A` 与 `A·(1 + T^p)` 的对数导数读数完全相同。 -/
theorem logDeriv_mul_one_add_X_pow_char [Fact p.Prime] (A : F⟦X⟧)
    (hA : constantCoeff A ≠ 0) :
    logDeriv (A * (1 + X ^ p)) = logDeriv A := by
  have hC : eulerHasse (1 + X ^ p : F⟦X⟧) = 0 := eulerHasse_one_add_X_pow_char
  have hC0 : constantCoeff (1 + X ^ p : F⟦X⟧) ≠ 0 := by
    have hp0 : p ≠ 0 := Nat.Prime.ne_zero Fact.out
    have h1 : constantCoeff (X ^ p : F⟦X⟧) = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_X_pow]
      rw [if_neg (Ne.symm hp0)]
    rw [constantCoeff.map_add, constantCoeff_one, h1]
    simp
  rw [logDeriv_mul A (1 + X ^ p) hA hC0, logDeriv_eq_zero hC, add_zero]

/-- **反向定理**：两个归一化因子读数相同，当且仅当它们的比只含 `T^p` 幂次
（即比属于 `1 + T^p·F[[T^p]]`）。 -/
theorem logDeriv_eq_iff_ratio {A B : F⟦X⟧} (hA : coeff 0 A = 1) (hB : coeff 0 B = 1) :
    logDeriv A = logDeriv B ↔
      ∃ φ : F⟦X⟧, B = A * φ ∧ eulerHasse φ = 0 ∧ coeff 0 φ = 1 := by
  have hcA : constantCoeff A = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hA]
  have ha0 : constantCoeff A ≠ 0 := by rw [hcA]; exact one_ne_zero
  constructor
  · intro hG
    refine ⟨A⁻¹ * B, ?_, ?_, ?_⟩
    · rw [← mul_assoc, PowerSeries.mul_inv_cancel A ha0, one_mul]
    · have hAinv : eulerHasse (A⁻¹) = -(A⁻¹) ^ 2 * eulerHasse A := by
        unfold eulerHasse
        rw [derivative_inv']
        ring
      have hGA : eulerHasse A = logDeriv A * A := by
        unfold logDeriv
        rw [mul_assoc, PowerSeries.inv_mul_cancel A ha0, mul_one]
      have hGB : eulerHasse B = logDeriv B * B := by
        unfold logDeriv
        have hcB : constantCoeff B = 1 := by
          rw [← coeff_zero_eq_constantCoeff_apply, hB]
        rw [mul_assoc, PowerSeries.inv_mul_cancel B (by rw [hcB]; exact one_ne_zero), mul_one]
      calc eulerHasse (A⁻¹ * B)
          = eulerHasse (A⁻¹) * B + A⁻¹ * eulerHasse B := eulerHasse_mul A⁻¹ B
        _ = (-(A⁻¹) ^ 2 * (logDeriv A * A)) * B + A⁻¹ * (logDeriv B * B) := by
            rw [hAinv, hGA, hGB]
        _ = (-(A⁻¹) ^ 2 * (logDeriv A * A)) * B + A⁻¹ * (logDeriv A * B) := by rw [hG]
        _ = 0 := by
          have h1 : A⁻¹ * A = (1 : F⟦X⟧) := PowerSeries.inv_mul_cancel A ha0
          have hA2 : (A⁻¹ : F⟦X⟧) ^ 2 * A = A⁻¹ := by
            rw [pow_two, mul_assoc, h1, mul_one]
          rw [show (-(A⁻¹) ^ 2 * (logDeriv A * A)) * B
              = -(logDeriv A * ((A⁻¹) ^ 2 * A) * B) from by ring, hA2]
          ring
    · have hAinv : constantCoeff (A⁻¹) = 1 := by
        rw [constantCoeff_inv, hcA, inv_one]
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff.map_mul, hAinv,
        show (constantCoeff B : F) = 1 from by
          rw [← coeff_zero_eq_constantCoeff_apply, hB], mul_one]
  · rintro ⟨φ, hB, hEφ, hφ0⟩
    have hφ0' : constantCoeff φ ≠ 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, hφ0]
      exact one_ne_zero
    rw [hB, logDeriv_mul A φ ha0 hφ0', logDeriv_eq_zero hEφ, add_zero]

/-- **反向定理（系数形式）**：两个归一化因子的读数相同，当且仅当它们的比
`φ` 常数项为 `1`，且所有非 `p` 倍数的系数为零，即 `φ ∈ 1 + T^p·F[[T^p]]`。 -/
theorem logDeriv_eq_iff_coeff {A B : F⟦X⟧} (hA : coeff 0 A = 1)
    (hB : coeff 0 B = 1) :
    logDeriv A = logDeriv B ↔
      ∃ φ : F⟦X⟧, B = A * φ ∧ coeff 0 φ = 1 ∧
        ∀ n, ¬ p ∣ n → coeff n φ = 0 := by
  rw [logDeriv_eq_iff_ratio hA hB]
  constructor
  · rintro ⟨φ, hB, hE, h0⟩
    refine ⟨φ, hB, h0, fun n hn => ?_⟩
    rcases (eulerHasse_eq_zero_iff_pow_char (p := p) (φ := φ)).mp hE n with hd | hc
    · exact absurd hd hn
    · exact hc
  · rintro ⟨φ, hB, h0, hcoeff⟩
    refine ⟨φ, hB, ?_, h0⟩
    exact (eulerHasse_eq_zero_iff_pow_char (p := p) (φ := φ)).mpr fun n =>
      (em (p ∣ n)).elim (fun hd => Or.inl hd) (fun hn => Or.inr (hcoeff n hn))

end CharPAmbiguity

end FormalDerivativeParity
