import FormalDerivativeParity.Problems.CubeTargetGeneral
import FormalDerivativeParity.Problems.MonicDegreeFintype
import FormalDerivativeParity.Problems.DivisibilityCounts

/-!
# 表示计数等于三元组计数

`MonicDegreeFintype` 定义了 `polyRepCount F m`（`m` 次首一加数中两端都不可约的个数）。
`CubeTargetGeneral` 证明了 `F = H³` 的表示与三元组逐点等价。本模块把它升级为**计数恒等式**：

`polyRepCount (H³) (3h-1) = # {三元组 | P 与 H³-P 都不可约}`，

其中三元组是 `A, B ∈ degreeLT h`、`C` 首一且 `deg C = h-1`，对应
`P = A³ + XB³ + X²C³`。两个方向都用规范分解：`P ↦ (cubeA P, cubeB P, cubeC P)` 与
`(A,B,C) ↦ A³+XB³+X²C³`，互为单射（`cube_decomp_spec` 与 `cube_decomp_eq_of`）。

这把蓝图中的 `R(F)` 与筛法研究的样本空间（三元组计数）接起来：
`R(H³) > 0` 当且仅当三元组计数为正。
-/

namespace FormalDerivativeParity

open Polynomial

/-- `F = H³` 的候选三元组：`A, B` 次数小于 `h`，`C` 首一且次数为 `h-1`。 -/
abbrev CubeTriple (h : ℕ) : Type :=
  Polynomial.degreeLT (ZMod 3) h × Polynomial.degreeLT (ZMod 3) h ×
    {C : (ZMod 3)[X] // C.Monic ∧ C.natDegree = h - 1}

/-- 三元组对应的多项式 `A³ + X B³ + X² C³`。 -/
noncomputable def cubeTriplePoly {h : ℕ} (p : CubeTriple h) : (ZMod 3)[X] :=
  (p.1 : (ZMod 3)[X]) ^ 3 + X * (p.2.1 : (ZMod 3)[X]) ^ 3 + X ^ 2 * (p.2.2.1 : (ZMod 3)[X]) ^ 3

/-- `natDegree ≤ h - 1` 的多项式属于 `degreeLT h`。 -/
theorem mem_degreeLT_of_natDegree_le {p : (ZMod 3)[X]} {h : ℕ} (hh : 1 ≤ h)
    (hp : p.natDegree ≤ h - 1) : p ∈ Polynomial.degreeLT (ZMod 3) h := by
  rw [mem_degreeLT]
  rcases eq_or_ne p 0 with h0 | h0
  · rw [h0]
    simp
  · rw [degree_eq_natDegree h0]
    exact_mod_cast (by omega : p.natDegree < h)

/-- `degreeLT h` 的元素的次数不超过 `h - 1`。 -/
theorem natDegree_le_of_mem_degreeLT' {p : (ZMod 3)[X]} {h : ℕ} (hh : 1 ≤ h)
    (hp : p ∈ Polynomial.degreeLT (ZMod 3) h) : p.natDegree ≤ h - 1 := by
  rcases eq_or_ne p 0 with h0 | h0
  · rw [h0]
    simp
  · have hdeg := mem_degreeLT.mp hp
    rw [degree_eq_natDegree h0] at hdeg
    have hlt : p.natDegree < h := by exact_mod_cast hdeg
    omega

section Maps

/-- 表示到三元组：取规范分解的三个槽。 -/
noncomputable def repToTriple {H : (ZMod 3)[X]} {h : ℕ} (hh : 1 ≤ h)
    (P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = 3 * h - 1 ∧
      Irreducible P ∧ Irreducible (H ^ 3 - P)}) :
    {p : CubeTriple h // Irreducible (cubeTriplePoly p) ∧
      Irreducible (H ^ 3 - cubeTriplePoly p)} := by
  classical
  obtain ⟨P, hPm, hPd, hPirr, hQirr⟩ := P
  obtain ⟨hA, hB, hCm, hCd⟩ := triple_conditions_sq (k := h) hh hPm hPd
  have hPsum : P = cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3 :=
    (cube_decomp_spec P).1
  let p : CubeTriple h :=
    (⟨cubeA P, mem_degreeLT_of_natDegree_le hh hA⟩,
     ⟨cubeB P, mem_degreeLT_of_natDegree_le hh hB⟩, ⟨cubeC P, hCm, hCd⟩)
  have hp : cubeTriplePoly p = cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3 := rfl
  refine ⟨p, ?_, ?_⟩
  · rw [hp, ← hPsum]
    exact hPirr
  · rw [hp, ← hPsum]
    exact hQirr

/-- 三元组到表示：`P = A³ + XB³ + X²C³`。 -/
noncomputable def tripleToRep {H : (ZMod 3)[X]} {h : ℕ} (hh : 1 ≤ h) (hHm : H.Monic)
    (hHd : H.natDegree = h)
    (p : {p : CubeTriple h // Irreducible (cubeTriplePoly p) ∧
      Irreducible (H ^ 3 - cubeTriplePoly p)}) :
    {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = 3 * h - 1 ∧
      Irreducible P ∧ Irreducible (H ^ 3 - P)} := by
  classical
  obtain ⟨⟨A, B, C⟩, hPirr, hQirr⟩ := p
  have hA : (A : (ZMod 3)[X]).natDegree ≤ h - 1 := natDegree_le_of_mem_degreeLT' hh A.2
  have hB : (B : (ZMod 3)[X]).natDegree ≤ h - 1 := natDegree_le_of_mem_degreeLT' hh B.2
  have hCm : C.1.Monic := C.2.1
  have hCd : C.1.natDegree = h - 1 := C.2.2
  have hCne : C.1 ≠ 0 := hCm.ne_zero
  have hC3deg : natDegree (X ^ 2 * C.1 ^ 3) = 3 * h - 1 := by
    rw [natDegree_X_sq_mul_cube C.1 hCne, hCd]
    omega
  have hC3 : (X ^ 2 * C.1 ^ 3).Monic := (monic_X_pow 2).mul (hCm.pow 3)
  have hA3 : natDegree ((A : (ZMod 3)[X]) ^ 3) ≤ 3 * h - 3 := natDegree_cube_le_three hA
  have hXB : natDegree (X * (B : (ZMod 3)[X]) ^ 3) ≤ 3 * h - 2 := natDegree_X_mul_cube_le hh hB
  have hlow_lt : natDegree ((A : (ZMod 3)[X]) ^ 3 + X * (B : (ZMod 3)[X]) ^ 3) <
      natDegree (X ^ 2 * C.1 ^ 3) := by
    rw [hC3deg]
    have hlow : natDegree ((A : (ZMod 3)[X]) ^ 3 + X * (B : (ZMod 3)[X]) ^ 3) ≤ 3 * h - 2 :=
      le_trans (natDegree_add_le _ _) (max_le_iff.mpr ⟨by omega, hXB⟩)
    omega
  obtain ⟨hPmono, hPnat⟩ := monic_add_of_natDegree_lt
    (P := X ^ 2 * C.1 ^ 3) (h := (A : (ZMod 3)[X]) ^ 3 + X * (B : (ZMod 3)[X]) ^ 3)
    hC3 hlow_lt
  have hPmono' : (cubeTriplePoly (A, B, C)).Monic := by
    show ((A : (ZMod 3)[X]) ^ 3 + X * (B : (ZMod 3)[X]) ^ 3 + X ^ 2 * C.1 ^ 3).Monic
    convert hPmono using 1
    ring
  have hPnat' : (cubeTriplePoly (A, B, C)).natDegree = 3 * h - 1 := by
    show ((A : (ZMod 3)[X]) ^ 3 + X * (B : (ZMod 3)[X]) ^ 3 + X ^ 2 * C.1 ^ 3).natDegree = 3 * h - 1
    rw [show (A : (ZMod 3)[X]) ^ 3 + X * (B : (ZMod 3)[X]) ^ 3 + X ^ 2 * C.1 ^ 3 =
      X ^ 2 * C.1 ^ 3 + ((A : (ZMod 3)[X]) ^ 3 + X * (B : (ZMod 3)[X]) ^ 3) by ring]
    exact hPnat.trans hC3deg
  exact ⟨cubeTriplePoly (A, B, C), hPmono', hPnat', hPirr, hQirr⟩

/-- 表示到三元组的映射是单射。 -/
theorem repToTriple_injective {H : (ZMod 3)[X]} {h : ℕ} (hh : 1 ≤ h) :
    Function.Injective (repToTriple (H := H) hh) := by
  intro P P' heq
  have hval : (repToTriple (H := H) hh P).1 = (repToTriple (H := H) hh P').1 :=
    congrArg Subtype.val heq
  have hA : cubeA P.1 = cubeA P'.1 :=
    congrArg (fun p : CubeTriple h => (p.1 : (ZMod 3)[X])) hval
  have hB : cubeB P.1 = cubeB P'.1 :=
    congrArg (fun p : CubeTriple h => (p.2.1 : (ZMod 3)[X])) hval
  have hC : cubeC P.1 = cubeC P'.1 :=
    congrArg (fun p : CubeTriple h => (p.2.2.1 : (ZMod 3)[X])) hval
  apply Subtype.ext
  rw [(cube_decomp_spec P.1).1, (cube_decomp_spec P'.1).1, hA, hB, hC]

/-- 三元组到表示的映射是单射。 -/
theorem tripleToRep_injective {H : (ZMod 3)[X]} {h : ℕ} (hh : 1 ≤ h) (hHm : H.Monic)
    (hHd : H.natDegree = h) :
    Function.Injective (tripleToRep (H := H) hh hHm hHd) := by
  intro p p' heq
  obtain ⟨⟨A, B, C⟩, hPirr, hQirr⟩ := p
  obtain ⟨⟨A', B', C'⟩, hPirr', hQirr'⟩ := p'
  have hval : cubeTriplePoly (A, B, C) = cubeTriplePoly (A', B', C') :=
    congrArg Subtype.val heq
  have hdec : (A : (ZMod 3)[X]) = cubeA (cubeTriplePoly (A, B, C)) ∧
      (B : (ZMod 3)[X]) = cubeB (cubeTriplePoly (A, B, C)) ∧
      (C : (ZMod 3)[X]) = cubeC (cubeTriplePoly (A, B, C)) :=
    cube_decomp_eq_of (P := cubeTriplePoly (A, B, C)) rfl
  have hdec' : (A' : (ZMod 3)[X]) = cubeA (cubeTriplePoly (A', B', C')) ∧
      (B' : (ZMod 3)[X]) = cubeB (cubeTriplePoly (A', B', C')) ∧
      (C' : (ZMod 3)[X]) = cubeC (cubeTriplePoly (A', B', C')) :=
    cube_decomp_eq_of (P := cubeTriplePoly (A', B', C')) rfl
  obtain ⟨hA, hB, hC⟩ := hdec
  obtain ⟨hA', hB', hC'⟩ := hdec'
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    rw [hA, hA', hval]
  · apply Prod.ext
    · apply Subtype.ext
      rw [hB, hB', hval]
    · apply Subtype.ext
      rw [hC, hC', hval]

end Maps

/-- 表示计数等于三元组计数：`polyRepCount (H³) (3h-1) = # {三元组 | 两半不可约}`。 -/
theorem polyRepCount_cube_eq {H : (ZMod 3)[X]} {h : ℕ} (hh : 1 ≤ h) (hHm : H.Monic)
    (hHd : H.natDegree = h) :
    polyRepCount (H ^ 3) (3 * h - 1)
      = Nat.card {p : CubeTriple h // Irreducible (cubeTriplePoly p) ∧
          Irreducible (H ^ 3 - cubeTriplePoly p)} := by
  classical
  have hleft : polyRepCount (H ^ 3) (3 * h - 1)
      = Nat.card {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = 3 * h - 1 ∧
          Irreducible P ∧ Irreducible (H ^ 3 - P)} := by
    unfold polyRepCount
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    exact
      { toFun := fun p => ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2⟩
        invFun := fun p => ⟨⟨p.1, p.2.1, p.2.2.1⟩, p.2.2.2.1, p.2.2.2.2⟩
        left_inv := fun p => rfl
        right_inv := fun p => rfl }
  rw [hleft]
  haveI : Finite {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = 3 * h - 1 ∧
      Irreducible P ∧ Irreducible (H ^ 3 - P)} :=
    Finite.of_injective
      (fun P => (⟨P.1, P.2.1, P.2.2.1⟩ : MonicDeg (F := ZMod 3) (3 * h - 1)))
      (fun P Q hpq => Subtype.ext
        (congrArg (fun m : MonicDeg (F := ZMod 3) (3 * h - 1) => (m : (ZMod 3)[X])) hpq))
  refine le_antisymm ?_ ?_
  · exact Nat.card_le_card_of_injective (repToTriple (H := H) hh)
      (repToTriple_injective hh)
  · exact Nat.card_le_card_of_injective (tripleToRep (H := H) hh hHm hHd)
      (tripleToRep_injective hh hHm hHd)

-- 公理审计
#print axioms mem_degreeLT_of_natDegree_le
#print axioms natDegree_le_of_mem_degreeLT'
#print axioms repToTriple_injective
#print axioms tripleToRep_injective
#print axioms polyRepCount_cube_eq

end FormalDerivativeParity
