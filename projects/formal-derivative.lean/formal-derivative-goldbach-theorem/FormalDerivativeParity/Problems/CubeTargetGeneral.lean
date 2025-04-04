import FormalDerivativeParity.Problems.CubeDerivativeFiber
import FormalDerivativeParity.Problems.CubeTargetRepresentation

/-!
# 一般首一目标的表示—三元组归约（全部三个次数剩余类）

`CubeTargetRepresentation` 只处理 `F = H³`（`n ≡ 0 (mod 3)`）并以 `deg(H - A) = h`
作为额外条件。本模块把归约推广到**任意**首一目标 `F`，并覆盖 `n` 的三个剩余类。
记 `m = n - 1`，`P = A³ + X B³ + X² C³` 是较小加数的规范分解；主导槽由 `m mod 3` 决定：

* `m ≡ 2`（`triple_conditions_sq` / `representation_of_triple_sq`，对应 `n ≡ 0`）：
  `C` 首一、`deg C = k - 1`，`deg A, deg B ≤ k - 1`（`n = 3k`）；
* `m ≡ 0`（`triple_conditions_cube` / `representation_of_triple_cube`，对应 `n ≡ 1`）：
  `A` 首一、`deg A = k`，`deg B, deg C ≤ k - 1`（`n = 3k + 1`）；
* `m ≡ 1`（`triple_conditions_X_mul` / `representation_of_triple_X_mul`，对应 `n ≡ 2`）：
  `B` 首一、`deg B = k`，`deg A ≤ k`、`deg C ≤ k - 1`（`n = 3k + 2`）。

在每个情形里，`F - P` 都自动首一且次数为 `n`（因为 `deg P = n - 1 < n`），
所以反向只需 `P` 与 `F - P` 都不可约。主导槽的首一性来自特征三的 `x³ = x`：
首项系数满足 `c³ = 1` 推出 `c = 1`。

这样全称目标（任意首一 `F`）的 `(n-1, n)` 表示问题等价于相应次数条件下
三元组的“两半同时不可约”问题，不再只限于立方目标。
-/

namespace FormalDerivativeParity

open Polynomial

/-- 特征三中 `x³ = x`。 -/
theorem cube_eq_self (x : ZMod 3) : x ^ 3 = x := ZMod.pow_card x

/-- 立方首项系数为 `1` 时首项系数为 `1`。 -/
theorem monic_of_cube_leadingCoeff {A : (ZMod 3)[X]} (h : A.leadingCoeff ^ 3 = 1) :
    A.Monic := by
  have h1 : A.leadingCoeff = 1 := by
    rw [← cube_eq_self A.leadingCoeff]
    exact h
  exact h1

/-- `deg P < deg F` 且 `F` 首一时，`F - P` 首一且次数不变。 -/
theorem monic_sub_of_natDegree_lt {F P : (ZMod 3)[X]} (hF : F.Monic)
    (h : P.natDegree < F.natDegree) : (F - P).Monic ∧ (F - P).natDegree = F.natDegree := by
  have hdeg : P.degree < F.degree := by
    rw [degree_eq_natDegree hF.ne_zero]
    rcases eq_or_ne P 0 with h0 | h0
    · rw [h0, degree_zero]
      simp
    · rw [degree_eq_natDegree h0]
      exact_mod_cast h
  exact ⟨hF.sub_of_left hdeg, natDegree_sub_eq_left_of_natDegree_lt h⟩

section Sq

/-- `n ≡ 0 (mod 3)`（`m = 3k - 1`）：较小加数的规范三元组满足次数条件。 -/
theorem triple_conditions_sq {P : (ZMod 3)[X]} {k : ℕ} (hk : 1 ≤ k)
    (hPm : P.Monic) (hPd : P.natDegree = 3 * k - 1) :
    natDegree (cubeA P) ≤ k - 1 ∧ natDegree (cubeB P) ≤ k - 1 ∧
      (cubeC P).Monic ∧ natDegree (cubeC P) = k - 1 := by
  classical
  have hPd' : P.natDegree = 3 * (k - 1) + 2 := by omega
  have hspec := cube_decomp_spec P
  have hP' : natDegree (cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3)
      = 3 * (k - 1) + 2 := by
    rw [← hspec.1]
    exact hPd'
  obtain ⟨-, hCdeg, -, hA_lt, hB_lt⟩ :=
    natDegree_dominant_sq (A := cubeA P) (B := cubeB P) (K := cubeC P) hP'
  refine ⟨?_, ?_, cubeC_monic hPm hPd', hCdeg⟩
  · rcases eq_or_ne (cubeA P) 0 with h0 | h0
    · rw [h0]
      simp
    · rw [natDegree_pow' (p := cubeA P) (n := 3) (pow_ne_zero 3 (fun h1 =>
        h0 (Polynomial.leadingCoeff_eq_zero.mp h1)))] at hA_lt
      omega
  · rcases eq_or_ne (cubeB P) 0 with h0 | h0
    · rw [h0]
      simp
    · rw [natDegree_X_mul_cube (cubeB P) h0] at hB_lt
      omega

/-- `n ≡ 0 (mod 3)`（`n = 3k`）：满足次数条件且两半不可约的三元组给出表示。 -/
theorem representation_of_triple_sq {F A B C : (ZMod 3)[X]} {k : ℕ} (hk : 1 ≤ k)
    (hFm : F.Monic) (hFd : F.natDegree = 3 * k)
    (hA : natDegree A ≤ k - 1) (hB : natDegree B ≤ k - 1)
    (hCm : C.Monic) (hCd : natDegree C = k - 1)
    (hPirr : Irreducible (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3))
    (hQirr : Irreducible (F - (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3))) :
    HasGoldbachAtDegree F (3 * k - 1) := by
  classical
  have hCne : C ≠ 0 := hCm.ne_zero
  have hC3deg : natDegree (X ^ 2 * C ^ 3) = 3 * k - 1 := by
    rw [natDegree_X_sq_mul_cube C hCne, hCd]
    omega
  have hC3 : (X ^ 2 * C ^ 3).Monic := (monic_X_pow 2).mul (hCm.pow 3)
  have hA3 : natDegree (A ^ 3) ≤ 3 * k - 3 := natDegree_cube_le_three hA
  have hXB : natDegree (X * B ^ 3) ≤ 3 * k - 2 := natDegree_X_mul_cube_le hk hB
  have hlow_lt : natDegree (A ^ 3 + X * B ^ 3) < natDegree (X ^ 2 * C ^ 3) := by
    rw [hC3deg]
    have hlow : natDegree (A ^ 3 + X * B ^ 3) ≤ 3 * k - 2 :=
      le_trans (natDegree_add_le _ _) (max_le_iff.mpr ⟨by omega, hXB⟩)
    omega
  obtain ⟨hPmono, hPnat⟩ := monic_add_of_natDegree_lt
    (P := X ^ 2 * C ^ 3) (h := A ^ 3 + X * B ^ 3) hC3 hlow_lt
  have hPdeg : natDegree (X ^ 2 * C ^ 3 + (A ^ 3 + X * B ^ 3)) = 3 * k - 1 :=
    hPnat.trans hC3deg
  have hPirr' : Irreducible (X ^ 2 * C ^ 3 + (A ^ 3 + X * B ^ 3)) := by
    convert hPirr using 1
    ring
  have hdegP : natDegree (X ^ 2 * C ^ 3 + (A ^ 3 + X * B ^ 3)) < F.natDegree := by
    rw [hPdeg, hFd]
    omega
  obtain ⟨hQmono, hQdeg⟩ := monic_sub_of_natDegree_lt hFm hdegP
  have hQirr' : Irreducible (F - (X ^ 2 * C ^ 3 + (A ^ 3 + X * B ^ 3))) := by
    convert hQirr using 1
    ring
  refine ⟨by rw [hFd]; omega, X ^ 2 * C ^ 3 + (A ^ 3 + X * B ^ 3), hPmono, hPdeg, hPirr',
    hQmono, hQdeg, hQirr'⟩

end Sq

section Cube

/-- `n ≡ 1 (mod 3)`（`m = 3k`）：`A` 槽首一且次数为 `k`，另两槽次数不超过 `k - 1`。 -/
theorem triple_conditions_cube {P : (ZMod 3)[X]} {k : ℕ} (hk : 1 ≤ k)
    (hPm : P.Monic) (hPd : P.natDegree = 3 * k) :
    (cubeA P).Monic ∧ natDegree (cubeA P) = k ∧
      natDegree (cubeB P) ≤ k - 1 ∧ natDegree (cubeC P) ≤ k - 1 := by
  classical
  have hspec := cube_decomp_spec P
  have hP' : natDegree (cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3) = 3 * k := by
    rw [← hspec.1]
    exact hPd
  obtain ⟨hAne, hAdeg, hXB_lt, hXC_lt⟩ := natDegree_dominant_cube hk hP'
  have hA3deg : (cubeA P ^ 3).natDegree = 3 * k := by
    rw [natDegree_pow' (p := cubeA P) (n := 3) (pow_ne_zero 3 (fun h1 =>
      hAne (Polynomial.leadingCoeff_eq_zero.mp h1))), hAdeg]
  have hA3coeff : (cubeA P ^ 3).coeff (3 * k) = (cubeA P).leadingCoeff ^ 3 := by
    rw [← hA3deg, coeff_natDegree, leadingCoeff_pow]
  have hPcoeff : (cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3).coeff (3 * k) =
      (cubeA P).leadingCoeff ^ 3 := by
    rw [coeff_add, coeff_add, hA3coeff, coeff_eq_zero_of_natDegree_lt hXB_lt,
      coeff_eq_zero_of_natDegree_lt hXC_lt, add_zero, add_zero]
  have hPone : (cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3).coeff (3 * k) = 1 := by
    rw [← hspec.1, ← hPd]
    exact hPm.coeff_natDegree
  have hlc : (cubeA P).leadingCoeff ^ 3 = 1 := by
    rw [← hPcoeff, hPone]
  refine ⟨monic_of_cube_leadingCoeff hlc, hAdeg, ?_, ?_⟩
  · rcases eq_or_ne (cubeB P) 0 with h0 | h0
    · rw [h0]
      simp
    · rw [natDegree_X_mul_cube (cubeB P) h0] at hXB_lt
      omega
  · rcases eq_or_ne (cubeC P) 0 with h0 | h0
    · rw [h0]
      simp
    · rw [natDegree_X_sq_mul_cube (cubeC P) h0] at hXC_lt
      omega

/-- `n ≡ 1 (mod 3)`（`n = 3k + 1`）：满足次数条件且两半不可约的三元组给出表示。 -/
theorem representation_of_triple_cube {F A B C : (ZMod 3)[X]} {k : ℕ} (hk : 1 ≤ k)
    (hFm : F.Monic) (hFd : F.natDegree = 3 * k + 1)
    (hAm : A.Monic) (hAd : natDegree A = k)
    (hB : natDegree B ≤ k - 1) (hC : natDegree C ≤ k - 1)
    (hPirr : Irreducible (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3))
    (hQirr : Irreducible (F - (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3))) :
    HasGoldbachAtDegree F (3 * k) := by
  classical
  have hAne : A ≠ 0 := hAm.ne_zero
  have hA3deg : natDegree (A ^ 3) = 3 * k := by
    rw [natDegree_pow' (p := A) (n := 3) (pow_ne_zero 3 (fun h1 =>
      hAne (Polynomial.leadingCoeff_eq_zero.mp h1))), hAd]
  have hA3 : (A ^ 3).Monic := hAm.pow 3
  have hXB : natDegree (X * B ^ 3) ≤ 3 * k - 2 := natDegree_X_mul_cube_le hk hB
  have hXC : natDegree (X ^ 2 * C ^ 3) ≤ 3 * k - 1 := by
    rcases eq_or_ne C 0 with h0 | h0
    · rw [h0]
      simp
    · rw [natDegree_X_sq_mul_cube C h0]
      omega
  have hlow : natDegree (X * B ^ 3 + X ^ 2 * C ^ 3) < natDegree (A ^ 3) := by
    rw [hA3deg]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · omega
    · omega
  obtain ⟨hPmono, hPnat⟩ := monic_add_of_natDegree_lt
    (P := A ^ 3) (h := X * B ^ 3 + X ^ 2 * C ^ 3) hA3 hlow
  have hPdeg : natDegree (A ^ 3 + (X * B ^ 3 + X ^ 2 * C ^ 3)) = 3 * k :=
    hPnat.trans hA3deg
  have hPirr' : Irreducible (A ^ 3 + (X * B ^ 3 + X ^ 2 * C ^ 3)) := by
    convert hPirr using 1
    ring
  have hdegP : natDegree (A ^ 3 + (X * B ^ 3 + X ^ 2 * C ^ 3)) < F.natDegree := by
    rw [hPdeg, hFd]
    omega
  obtain ⟨hQmono, hQdeg⟩ := monic_sub_of_natDegree_lt hFm hdegP
  have hQirr' : Irreducible (F - (A ^ 3 + (X * B ^ 3 + X ^ 2 * C ^ 3))) := by
    convert hQirr using 1
    ring
  refine ⟨by rw [hFd]; omega, A ^ 3 + (X * B ^ 3 + X ^ 2 * C ^ 3), hPmono, hPdeg, hPirr',
    hQmono, hQdeg, hQirr'⟩

end Cube

section XMul

/-- `n ≡ 2 (mod 3)`（`m = 3k + 1`）：`B` 槽首一且次数为 `k`，
`deg A ≤ k`、`deg C ≤ k - 1`。 -/
theorem triple_conditions_X_mul {P : (ZMod 3)[X]} {k : ℕ} (hk : 1 ≤ k)
    (hPm : P.Monic) (hPd : P.natDegree = 3 * k + 1) :
    (cubeB P).Monic ∧ natDegree (cubeB P) = k ∧
      natDegree (cubeA P) ≤ k ∧ natDegree (cubeC P) ≤ k - 1 := by
  classical
  have hspec := cube_decomp_spec P
  have hP' : natDegree (cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3)
      = 3 * k + 1 := by
    rw [← hspec.1]
    exact hPd
  obtain ⟨hBne, hBdeg, hXC_lt, hA3_lt⟩ := natDegree_dominant_X_mul hP'
  have hB3deg : (cubeB P ^ 3).natDegree = 3 * k := by
    rw [natDegree_pow' (p := cubeB P) (n := 3) (pow_ne_zero 3 (fun h1 =>
      hBne (Polynomial.leadingCoeff_eq_zero.mp h1))), hBdeg]
  have hB3coeff : (cubeB P ^ 3).coeff (3 * k) = (cubeB P).leadingCoeff ^ 3 := by
    rw [← hB3deg, coeff_natDegree, leadingCoeff_pow]
  have hXBcoeff : (X * cubeB P ^ 3).coeff (3 * k + 1) = (cubeB P).leadingCoeff ^ 3 := by
    rw [coeff_X_mul, hB3coeff]
  have hPcoeff : (cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3).coeff (3 * k + 1) =
      (cubeB P).leadingCoeff ^ 3 := by
    rw [coeff_add, coeff_add, coeff_eq_zero_of_natDegree_lt hA3_lt, hXBcoeff,
      coeff_eq_zero_of_natDegree_lt hXC_lt, zero_add, add_zero]
  have hPone : (cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3).coeff (3 * k + 1) = 1 := by
    rw [← hspec.1, ← hPd]
    exact hPm.coeff_natDegree
  have hlc : (cubeB P).leadingCoeff ^ 3 = 1 := by
    rw [← hPcoeff, hPone]
  refine ⟨monic_of_cube_leadingCoeff hlc, hBdeg, ?_, ?_⟩
  · rcases eq_or_ne (cubeA P) 0 with h0 | h0
    · rw [h0]
      simp
    · rw [natDegree_pow' (p := cubeA P) (n := 3) (pow_ne_zero 3 (fun h1 =>
        h0 (Polynomial.leadingCoeff_eq_zero.mp h1)))] at hA3_lt
      omega
  · rcases eq_or_ne (cubeC P) 0 with h0 | h0
    · rw [h0]
      simp
    · rw [natDegree_X_sq_mul_cube (cubeC P) h0] at hXC_lt
      omega

/-- `n ≡ 2 (mod 3)`（`n = 3k + 2`）：满足次数条件且两半不可约的三元组给出表示。 -/
theorem representation_of_triple_X_mul {F A B C : (ZMod 3)[X]} {k : ℕ} (hk : 1 ≤ k)
    (hFm : F.Monic) (hFd : F.natDegree = 3 * k + 2)
    (hA : natDegree A ≤ k) (hBm : B.Monic) (hBd : natDegree B = k)
    (hC : natDegree C ≤ k - 1)
    (hPirr : Irreducible (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3))
    (hQirr : Irreducible (F - (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3))) :
    HasGoldbachAtDegree F (3 * k + 1) := by
  classical
  have hBne : B ≠ 0 := hBm.ne_zero
  have hXBdeg : natDegree (X * B ^ 3) = 3 * k + 1 := by
    rw [natDegree_X_mul_cube B hBne, hBd]
  have hXB : (X * B ^ 3).Monic := monic_X.mul (hBm.pow 3)
  have hA3 : natDegree (A ^ 3) ≤ 3 * k := by
    rcases eq_or_ne A 0 with h0 | h0
    · rw [h0]
      simp
    · rw [natDegree_pow' (p := A) (n := 3) (pow_ne_zero 3 (fun h1 =>
        h0 (Polynomial.leadingCoeff_eq_zero.mp h1)))]
      omega
  have hXC : natDegree (X ^ 2 * C ^ 3) ≤ 3 * k - 1 := by
    rcases eq_or_ne C 0 with h0 | h0
    · rw [h0]
      simp
    · rw [natDegree_X_sq_mul_cube C h0]
      omega
  have hlow : natDegree (A ^ 3 + X ^ 2 * C ^ 3) < natDegree (X * B ^ 3) := by
    rw [hXBdeg]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · omega
    · omega
  obtain ⟨hPmono, hPnat⟩ := monic_add_of_natDegree_lt
    (P := X * B ^ 3) (h := A ^ 3 + X ^ 2 * C ^ 3) hXB hlow
  have hPdeg : natDegree (X * B ^ 3 + (A ^ 3 + X ^ 2 * C ^ 3)) = 3 * k + 1 :=
    hPnat.trans hXBdeg
  have hPirr' : Irreducible (X * B ^ 3 + (A ^ 3 + X ^ 2 * C ^ 3)) := by
    convert hPirr using 1
    ring
  have hdegP : natDegree (X * B ^ 3 + (A ^ 3 + X ^ 2 * C ^ 3)) < F.natDegree := by
    rw [hPdeg, hFd]
    omega
  obtain ⟨hQmono, hQdeg⟩ := monic_sub_of_natDegree_lt hFm hdegP
  have hQirr' : Irreducible (F - (X * B ^ 3 + (A ^ 3 + X ^ 2 * C ^ 3))) := by
    convert hQirr using 1
    ring
  refine ⟨by rw [hFd]; omega, X * B ^ 3 + (A ^ 3 + X ^ 2 * C ^ 3), hPmono, hPdeg, hPirr',
    hQmono, hQdeg, hQirr'⟩

end XMul

-- 公理审计
#print axioms cube_eq_self
#print axioms monic_of_cube_leadingCoeff
#print axioms monic_sub_of_natDegree_lt
#print axioms triple_conditions_sq
#print axioms representation_of_triple_sq
#print axioms triple_conditions_cube
#print axioms representation_of_triple_cube
#print axioms triple_conditions_X_mul
#print axioms representation_of_triple_X_mul

end FormalDerivativeParity
