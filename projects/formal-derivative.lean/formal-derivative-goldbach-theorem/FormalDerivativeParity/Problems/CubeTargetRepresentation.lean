import FormalDerivativeParity.Problems.CubeDerivativeFiber
import FormalDerivativeParity.Problems.GoldbachReduction

/-!
# `F = H³` 的表示与立方三元组

`CubeDerivativeFiber` 给出了规范分解与导数纤维。本模块把 `F = H³` 的表示问题
化归为立方三元组的次数条件：

* `cube_triple_of_representation`：任一表示 `P`（首一、次数 `3h-1`）的规范三元组满足
  `deg A, deg B ≤ h-1`、`C` 首一且 `deg C = h-1`、`deg(H-A) = h`；
* `representation_of_cube_triple`：反过来，满足这些次数条件且两段都不可约的三元组
  给出 `F = H³` 的 `(3h-1, 3h)` 表示。

于是 `F = H³` 的哥德巴赫表示恰好等价于在 `A` 的 `3^h` 个选择里找到两条不可约条件同时成立的点。
这是 §4 “按导数分组”的最后一层结构；不可约条件的计数仍需新的解析输入。
-/

namespace FormalDerivativeParity

open Polynomial

section Bounds

/-- `deg A ≤ h−1` 时 `A³` 的次数不超过 `3h−3`。 -/
theorem natDegree_cube_le_three {A : (ZMod 3)[X]} {h : ℕ} (hA : natDegree A ≤ h - 1) :
    natDegree (A ^ 3) ≤ 3 * h - 3 := by
  rcases eq_or_ne A 0 with h0 | h0
  · rw [h0]
    simp
  · rw [natDegree_pow' (p := A) (n := 3) (pow_ne_zero 3 (fun h1 =>
      h0 (Polynomial.leadingCoeff_eq_zero.mp h1)))]
    omega

/-- `deg B ≤ h−1`（`h ≥ 1`）时 `T * B³` 的次数不超过 `3h−2`。 -/
theorem natDegree_X_mul_cube_le {B : (ZMod 3)[X]} {h : ℕ} (hh : 1 ≤ h)
    (hB : natDegree B ≤ h - 1) : natDegree (X * B ^ 3) ≤ 3 * h - 2 := by
  rcases eq_or_ne B 0 with h0 | h0
  · rw [h0]
    simp
  · rw [natDegree_X_mul_cube B h0]
    omega

end Bounds

section Forward

/-- `F = H³` 的任一表示的规范三元组满足所需的次数条件。 -/
theorem cube_triple_of_representation {H P : (ZMod 3)[X]} {h : ℕ} (hh : 1 ≤ h)
    (hH : natDegree H = h) (hPm : P.Monic) (hPd : natDegree P = 3 * h - 1) :
    natDegree (cubeA P) ≤ h - 1 ∧ natDegree (cubeB P) ≤ h - 1 ∧
      (cubeC P).Monic ∧ natDegree (cubeC P) = h - 1 ∧ natDegree (H - cubeA P) = h := by
  classical
  have hPd' : natDegree P = 3 * (h - 1) + 2 := by omega
  have hspec := cube_decomp_spec P
  have hP' : natDegree (cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3)
      = 3 * (h - 1) + 2 := by
    rw [← hspec.1]
    exact hPd'
  obtain ⟨-, hCdeg, -, hA_lt, hB_lt⟩ :=
    natDegree_dominant_sq (A := cubeA P) (B := cubeB P) (K := cubeC P) hP'
  refine ⟨?_, ?_, cubeC_monic (c := h - 1) hPm hPd', hCdeg, ?_⟩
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
  · exact (cube_target_dominant (H := H) (A := cubeA P) (B := cubeB P) (C := cubeC P) hh hH (by
      rw [← hspec.1]
      exact hPd)).1

end Forward

section Backward

/-- 满足次数条件的立方三元组给出 `F = H³` 的 `(3h−1, 3h)` 表示。 -/
theorem representation_of_cube_triple {H A B C : (ZMod 3)[X]} {h : ℕ} (hh : 1 ≤ h)
    (hHm : H.Monic) (hHd : natDegree H = h)
    (hA : natDegree A ≤ h - 1) (hB : natDegree B ≤ h - 1)
    (hCm : C.Monic) (hCd : natDegree C = h - 1)
    (hHA : natDegree (H - A) = h)
    (hPirr : Irreducible (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3))
    (hQirr : Irreducible ((H - A) ^ 3 + X * (-B) ^ 3 + X ^ 2 * (-C) ^ 3)) :
    HasGoldbachAtDegree (H ^ 3) (3 * h - 1) := by
  classical
  have hHne : H ≠ 0 := hHm.ne_zero
  have hH3deg : natDegree (H ^ 3) = 3 * h := by
    rw [natDegree_pow' (p := H) (n := 3) (pow_ne_zero 3 (fun h0 =>
      hHne (Polynomial.leadingCoeff_eq_zero.mp h0))), hHd]
  -- 加数 `P` 的首一性与次数
  have hA3 : natDegree (A ^ 3) ≤ 3 * h - 3 := natDegree_cube_le_three hA
  have hXB : natDegree (X * B ^ 3) ≤ 3 * h - 2 := natDegree_X_mul_cube_le hh hB
  have hlow : natDegree (A ^ 3 + X * B ^ 3) ≤ 3 * h - 2 :=
    le_trans (natDegree_add_le _ _) (max_le_iff.mpr ⟨by omega, hXB⟩)
  have hCne : C ≠ 0 := hCm.ne_zero
  have hC3deg : natDegree (X ^ 2 * C ^ 3) = 3 * h - 1 := by
    rw [natDegree_X_sq_mul_cube C hCne, hCd]
    omega
  have hC3 : (X ^ 2 * C ^ 3).Monic := (monic_X_pow 2).mul (hCm.pow 3)
  have hlow_lt : natDegree (A ^ 3 + X * B ^ 3) < natDegree (X ^ 2 * C ^ 3) := by
    rw [hC3deg]
    omega
  obtain ⟨hPmono, hPnat⟩ := monic_add_of_natDegree_lt
    (P := X ^ 2 * C ^ 3) (h := A ^ 3 + X * B ^ 3) hC3 hlow_lt
  have hPdeg : natDegree (X ^ 2 * C ^ 3 + (A ^ 3 + X * B ^ 3)) = 3 * h - 1 :=
    hPnat.trans hC3deg
  have hPirr' : Irreducible (X ^ 2 * C ^ 3 + (A ^ 3 + X * B ^ 3)) := by
    convert hPirr using 1
    ring
  -- 互补端 `Q = H³ - P`
  have hHAmono : (H - A).Monic := by
    refine hHm.sub_of_left ?_
    rw [degree_eq_natDegree hHne, hHd]
    rcases eq_or_ne A 0 with h0 | h0
    · rw [h0]
      simp
    · rw [degree_eq_natDegree h0]
      have hlt : natDegree A < h := by omega
      exact_mod_cast hlt
  have hHAne : H - A ≠ 0 := hHAmono.ne_zero
  have hHA3deg : natDegree ((H - A) ^ 3) = 3 * h := by
    rw [natDegree_pow' (p := H - A) (n := 3) (pow_ne_zero 3 (fun h0 =>
      hHAne (Polynomial.leadingCoeff_eq_zero.mp h0))), hHA]
  have hXB' : natDegree (X * (-B) ^ 3) ≤ 3 * h - 2 := by
    have h1 : X * (-B) ^ 3 = -(X * B ^ 3) := by ring
    rw [h1, natDegree_neg]
    exact hXB
  have hXC' : natDegree (X ^ 2 * (-C) ^ 3) = 3 * h - 1 := by
    have h1 : X ^ 2 * (-C) ^ 3 = -(X ^ 2 * C ^ 3) := by ring
    rw [h1, natDegree_neg]
    exact hC3deg
  have hQlow : natDegree (X * (-B) ^ 3 + X ^ 2 * (-C) ^ 3) ≤ 3 * h - 1 :=
    le_trans (natDegree_add_le _ _) (max_le_iff.mpr ⟨by omega, by omega⟩)
  have hHA3mono : ((H - A) ^ 3).Monic := hHAmono.pow 3
  have hQlow_lt : natDegree (X * (-B) ^ 3 + X ^ 2 * (-C) ^ 3) < natDegree ((H - A) ^ 3) := by
    rw [hHA3deg]
    omega
  obtain ⟨hQmono, hQnat⟩ := monic_add_of_natDegree_lt
    (P := (H - A) ^ 3) (h := X * (-B) ^ 3 + X ^ 2 * (-C) ^ 3) hHA3mono hQlow_lt
  have hQdeg : natDegree ((H - A) ^ 3 + (X * (-B) ^ 3 + X ^ 2 * (-C) ^ 3)) = 3 * h :=
    hQnat.trans hHA3deg
  have hQirr' : Irreducible ((H - A) ^ 3 + (X * (-B) ^ 3 + X ^ 2 * (-C) ^ 3)) := by
    convert hQirr using 1
    ring
  -- `H³ - P` 就是上面这段
  have hsub : H ^ 3 - (X ^ 2 * C ^ 3 + (A ^ 3 + X * B ^ 3)) =
      (H - A) ^ 3 + (X * (-B) ^ 3 + X ^ 2 * (-C) ^ 3) := by
    rw [show X ^ 2 * C ^ 3 + (A ^ 3 + X * B ^ 3) = A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 by
      ring]
    rw [cube_target_decomposition]
    ring
  have hQmono' : (H ^ 3 - (X ^ 2 * C ^ 3 + (A ^ 3 + X * B ^ 3))).Monic := by
    rw [hsub]
    exact hQmono
  have hQdeg' : natDegree (H ^ 3 - (X ^ 2 * C ^ 3 + (A ^ 3 + X * B ^ 3))) =
      natDegree (H ^ 3) := by
    rw [hsub, hQdeg, hH3deg]
  have hQirr'' : Irreducible (H ^ 3 - (X ^ 2 * C ^ 3 + (A ^ 3 + X * B ^ 3))) := by
    rw [hsub]
    exact hQirr'
  refine ⟨?_, X ^ 2 * C ^ 3 + (A ^ 3 + X * B ^ 3), hPmono, hPdeg, hPirr', hQmono', hQdeg',
    hQirr''⟩
  rw [hH3deg]
  omega

end Backward

section CubeRoot

/-- 特征三：模不可约 `L`，方程 `A³ ≡ c` 的解在模 `L` 下至多一个。
证明用 `A³ - A'³ = (A - A')³` 与 `L` 的不可约性（三次幂逐次分解）。 -/
theorem dvd_sub_of_cube_sub_dvd {L c A A' : (ZMod 3)[X]} (hL : Irreducible L)
    (hA : L ∣ A ^ 3 - c) (hA' : L ∣ A' ^ 3 - c) : L ∣ A - A' := by
  have h : L ∣ (A - A') ^ 3 := by
    have h' : L ∣ A ^ 3 - A' ^ 3 := by
      rw [show A ^ 3 - A' ^ 3 = (A ^ 3 - c) - (A' ^ 3 - c) by ring]
      exact hA.sub hA'
    rwa [← sub_pow_char] at h'
  exact (irreducible_iff_prime.mp hL).dvd_of_dvd_pow h

end CubeRoot

-- 公理审计
#print axioms cubeC_monic
#print axioms cube_triple_of_representation
#print axioms representation_of_cube_triple
#print axioms dvd_sub_of_cube_sub_dvd

end FormalDerivativeParity
