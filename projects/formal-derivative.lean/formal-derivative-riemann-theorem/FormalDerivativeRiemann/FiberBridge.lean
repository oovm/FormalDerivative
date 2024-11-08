import FormalDerivativeRiemann.StepanovInfra
import FormalDerivativeRiemann.FiberBound

/-!
# 有限纤维到范数重数

对 `F = A(x) + yB(x)`、`N_F = A² - M B²`，固定 `a`，定义

`Z_F(a) = {b | b² = M(a), F(a,b) = 0}`。

本文件证明 `#Z_F(a) ≤ mult_a(N_F)`（在 `N_F ≠ 0` 时），不引入局部环或离散赋值：

* 一个点：`N_F(a) = 0`，故 `a` 至少贡献一个范数根重数；
* 两个点 `b, -b`：相减得 `B(a)=0`、`A(a)=0`，故 `(X-a)² | N_F`，贡献至少两个重数。

分支点 `b = 0` 由“只有一个点”分支覆盖。
-/

namespace FormalDerivativeRiemann

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 5]

/-- 特征 `5` 中 `2 ≠ 0`。 -/
theorem two_ne_zero : (2 : F) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : F) = 0 := h
  rw [CharP.cast_eq_zero_iff F 5 2] at h'
  norm_num at h'

/-- 固定 `a` 的有限纤维。 -/
noncomputable def fiberZ (f : CurveFun (F := F)) (a : F) : Finset F :=
  Finset.univ.filter (fun b => b ^ 2 = (M2P (F := F)).eval a ∧ f.evalAt a b = 0)

/-- `fiberZ` 的成员判定。 -/
theorem mem_fiberZ {f : CurveFun (F := F)} {a b : F} :
    b ∈ fiberZ f a ↔ b ^ 2 = (M2P (F := F)).eval a ∧ f.evalAt a b = 0 := by
  simp [fiberZ]

/-- 纤维至多两个点。 -/
theorem fiberZ_card_le_two
    (f : CurveFun (F := F)) (a : F) :
    (fiberZ f a).card ≤ 2 := by
  classical
  by_cases h : (fiberZ (F := F) f a).Nonempty
  · rcases h with ⟨b0, hb0⟩
    have hb0mem := mem_fiberZ.mp hb0
    have hb0sq : b0 ^ 2 = (M2P (F := F)).eval a := hb0mem.1
    have hsub : fiberZ (F := F) f a ⊆ {b0, -b0} := by
      intro b hb
      have hbmem := mem_fiberZ.mp hb
      have hbsq : b ^ 2 = (M2P (F := F)).eval a := hbmem.1
      have hsq : b ^ 2 = b0 ^ 2 := by rw [hbsq, hb0sq]
      rcases (sq_eq_sq_iff_eq_or_eq_neg b b0).mp hsq with h | h
      · simp [h]
      · simp [h]
    calc (fiberZ (F := F) f a).card ≤ ({b0, -b0} : Finset F).card :=
          Finset.card_le_card hsub
      _ ≤ 2 := by
          calc ({b0, -b0} : Finset F).card ≤ ({-b0} : Finset F).card + 1 :=
                Finset.card_insert_le _ _
            _ = 2 := by simp
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h]
    simp

/-- **有限纤维桥**：`#Z_F(a) ≤ mult_a(N_F)`。 -/
theorem fiberZ_card_le_rootMultiplicity
    (f : CurveFun (F := F)) (a : F) (hnorm : f.norm ≠ 0) :
    (fiberZ f a).card ≤ f.norm.rootMultiplicity a := by
  classical
  have hcard2 := fiberZ_card_le_two (F := F) f a
  interval_cases h : (fiberZ (F := F) f a).card
  · simp [h]
  · -- 一个点
    rcases Finset.card_eq_one.mp h with ⟨b, hb⟩
    have hbZ : b ∈ fiberZ (F := F) f a := by
      rw [hb]
      simp
    have hbmem := mem_fiberZ.mp hbZ
    have hbsq : b ^ 2 = (M2P (F := F)).eval a := hbmem.1
    have hbF : f.evalAt a b = 0 := hbmem.2
    have hroot : IsRoot f.norm a := by
      rw [IsRoot]
      exact CurveFun.norm_eval_zero_of_evalAt_zero f hbsq hbF
    have hpos : 0 < f.norm.rootMultiplicity a :=
      (rootMultiplicity_pos hnorm).mpr hroot
    omega
  · -- 两个点
    have h1lt : 1 < (fiberZ (F := F) f a).card := by omega
    rw [Finset.one_lt_card] at h1lt
    rcases h1lt with ⟨b1, hb1, b2, hb2, hne⟩
    have hb1mem := mem_fiberZ.mp hb1
    have hb2mem := mem_fiberZ.mp hb2
    have hb1sq : b1 ^ 2 = (M2P (F := F)).eval a := hb1mem.1
    have hb2sq : b2 ^ 2 = (M2P (F := F)).eval a := hb2mem.1
    have hsq : b1 ^ 2 = b2 ^ 2 := by rw [hb1sq, hb2sq]
    rcases (sq_eq_sq_iff_eq_or_eq_neg b1 b2).mp hsq with heq | hneg
    · exact absurd heq hne
    · have hb2eq : b2 = -b1 := by
        have h : -b1 = b2 := by
          simpa using congrArg Neg.neg hneg
        exact h.symm
      have hb1ne0 : b1 ≠ 0 := by
        intro h0
        apply hne
        simpa [hb2eq, h0]
      have hb1F : f.a.eval a + b1 * f.b.eval a = 0 := hb1mem.2
      have hb2F : f.a.eval a + b2 * f.b.eval a = 0 := hb2mem.2
      have hb2F' : f.a.eval a + (-b1) * f.b.eval a = 0 := by
        simpa [hb2eq] using hb2F
      have h2bB : (2 : F) * b1 * f.b.eval a = 0 := by
        linear_combination hb1F - hb2F'
      have hB : f.b.eval a = 0 := by
        have h2b : (2 : F) * b1 ≠ 0 :=
          mul_ne_zero two_ne_zero hb1ne0
        exact (mul_eq_zero.mp h2bB).resolve_left h2b
      have hA : f.a.eval a = 0 := by
        have := hb1F
        rw [hB, mul_zero, add_zero] at this
        exact this
      have hdA : (X - C a : F[X]) ∣ f.a :=
        dvd_iff_isRoot.mpr (by simpa [IsRoot] using hA)
      have hdB : (X - C a : F[X]) ∣ f.b :=
        dvd_iff_isRoot.mpr (by simpa [IsRoot] using hB)
      have hdvd : (X - C a : F[X]) ^ 2 ∣ f.norm := by
        unfold CurveFun.norm
        apply dvd_sub
        · exact pow_dvd_pow_of_dvd hdA 2
        · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdB 2) (M2P (F := F))
      have h2le : 2 ≤ f.norm.rootMultiplicity a :=
        (le_rootMultiplicity_iff hnorm).mpr hdvd
      omega

end FormalDerivativeRiemann
