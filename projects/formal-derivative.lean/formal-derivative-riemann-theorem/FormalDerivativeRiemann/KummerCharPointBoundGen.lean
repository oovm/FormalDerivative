import FormalDerivativeRiemann.KummerCharSum
import FormalDerivativeRiemann.KummerEuler
import FormalDerivativeRiemann.KummerPointCountSharpGen
import FormalDerivativeRiemann.KummerCollisionParamsGen

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Kummer 点数偏差的特征和反演（逻辑块 S88）

在 `m∣#F−1` 时，逐底点使用 Kummer 纤维的特征和公式：

* 平凡特征恰好给出非零底值个数，与 `D(x)=0` 的点合并后，
  `#曲线点 = #F + Σ_{χ≠1} Sχ(D)`；
* 对 `a∈Fˣ`，`Sχ(C(a)D)=χ(a)Sχ(D)`；
* 对所有扭曲的偏差在 `Fˣ` 上求和为零；
* 用 `χ⁻¹` 正交加权得到 `(#F−1)Sχ(D)`。

因此若所有非零扭曲 `C(a)D` 都满足统一上界 `N_a≤#F+B`，则
`‖Sχ(D)‖≤2B`：正偏差与负偏差在总和中相消，正偏差总量至多 `(#F−1)B`。
本块只做这个一般的傅里叶反演，不声称已经给出 L 多项式的全部根。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

noncomputable local instance instDecidableEqXm : DecidableEq (Xm F m) := Classical.decEq _

/-- 一个 `m` 阶乘法特征在 `D` 上的完全特征和（零点贡献为 `0`）。 -/
noncomputable def kummerSsum (D : F[X]) (ψ : Xm F m) : ℂ :=
  ∑ x : F, kummerChar (ψ : MulChar Fˣ ℂ) (D.eval x)

/-- 单个底点的纤维点数：零点贡献 `1`，非零点为全部 `m` 阶特征和。 -/
theorem kummerFiber_card_char_sum (hm0 : 0 < m)
    (hm : m ∣ Fintype.card F - 1) (D : F[X]) (x : F) :
    ((kummerFiber m D x).card : ℂ) =
      if D.eval x = 0 then 1
      else ∑ ψ : Xm F m, kummerChar (ψ : MulChar Fˣ ℂ) (D.eval x) := by
  classical
  by_cases hx : D.eval x = 0
  · have hfib : kummerFiber m D x = {0} := by
      ext y
      simp only [kummerFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hy
        exact pow_eq_zero_iff hm0.ne' |>.mp (hy.trans hx)
      · intro hy
        rw [hy, zero_pow hm0.ne', hx]
    rw [hx, if_pos rfl, hfib]
    simp
  · rw [if_neg hx]
    have hmU : m ∣ Fintype.card Fˣ := by
      rw [Fintype.card_units]
      exact hm
    have hnat := kummer_fiber_char_sum (m := m) (hm := hmU) hm0 hx
    rw [Nat.card_eq_fintype_card] at hnat
    have hcard : (kummerFiber m D x).card
        = Fintype.card {y : F | y ^ m = D.eval x} := by
      simp [kummerFiber, Fintype.card_subtype]
    rw [hcard, hnat]
    apply Finset.sum_congr rfl
    intro ψ _
    exact (kummerChar_apply_unit (ψ : MulChar Fˣ ℂ) (Units.mk0 (D.eval x) hx)).symm

/-- 曲线仿射点数按底点纤维分解。 -/
theorem card_kummerAffine_eq_sum_fiber (D : F[X]) :
    (kummerAffineCurvePoints m D).card = ∑ x : F, (kummerFiber m D x).card := by
  classical
  let S := kummerAffineCurvePoints m D
  have hfib_eq : ∀ x : F, (S.filter (fun p : F × F => p.1 = x)).card
      = (kummerFiber m D x).card := by
    intro x
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [kummerFiber, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      have hp1 := Finset.mem_filter.mp hp.1
      rw [← hp.2]
      exact hp1.2
    · intro p hp q hq hpq
      rw [Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) hpq
    · intro y hy
      refine ⟨(x, y), ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [kummerFiber, Finset.mem_filter] at hy
        exact hy.2⟩, rfl⟩
  have h := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (s := S) (fun p _ => Finset.mem_univ _)
  rw [h]
  exact Finset.sum_congr rfl (fun x _ => hfib_eq x)

/-- 平凡特征和等于非零底值个数。 -/
theorem kummerSsum_one (D : F[X]) :
    kummerSsum D (1 : Xm F m)
      = ∑ x : F, if D.eval x = 0 then 0 else 1 := by
  classical
  unfold kummerSsum
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : D.eval x = 0
  · rw [hx, kummerChar_zero, if_pos rfl]
  · rw [if_neg hx]
    change kummerChar (1 : MulChar Fˣ ℂ) (D.eval x) = 1
    have h := kummerChar_apply_unit (1 : MulChar Fˣ ℂ) (Units.mk0 (D.eval x) hx)
    have hone : (1 : MulChar Fˣ ℂ) (Units.mk0 (D.eval x) hx) = 1 :=
      MulChar.one_apply (Group.isUnit (Units.mk0 (D.eval x) hx))
    rw [hone] at h
    exact h

/-- **点数偏差的非平凡特征和分解**。 -/
theorem kummerAffine_card_eq_card_add_sum_nontrivial (hm0 : 0 < m)
    (hm : m ∣ Fintype.card F - 1) (D : F[X]) :
    ((kummerAffineCurvePoints m D).card : ℂ)
      = (Fintype.card F : ℂ)
        + ∑ ψ ∈ (Finset.univ : Finset (Xm F m)).erase 1, kummerSsum D ψ := by
  classical
  have hfiber : ∀ x : F, ((kummerFiber m D x).card : ℂ)
      = (if D.eval x = 0 then 1 else 0)
        + ∑ ψ : Xm F m, kummerChar (ψ : MulChar Fˣ ℂ) (D.eval x) := by
    intro x
    rw [kummerFiber_card_char_sum hm0 hm D x]
    by_cases hx : D.eval x = 0
    · rw [hx]
      simp only [if_pos rfl, kummerChar_zero, Finset.sum_const_zero, add_zero]
    · rw [if_neg hx, if_neg hx, zero_add]
  have hZ : (∑ x : F, (if D.eval x = 0 then 1 else 0))
      + kummerSsum D (1 : Xm F m) = Fintype.card F := by
    rw [kummerSsum_one]
    have hpoint : ∀ x : F, (if D.eval x = 0 then (1 : ℂ) else 0)
        + (if D.eval x = 0 then 0 else 1) = 1 := by
      intro x
      by_cases hx : D.eval x = 0 <;> simp [hx]
    calc
      (∑ x : F, (if D.eval x = 0 then 1 else 0))
          + ∑ x : F, (if D.eval x = 0 then 0 else 1)
          = ∑ x : F, ((if D.eval x = 0 then (1 : ℂ) else 0)
              + (if D.eval x = 0 then 0 else 1)) := by rw [Finset.sum_add_distrib]
      _ = ∑ _x : F, (1 : ℂ) := Finset.sum_congr rfl (fun x _ => hpoint x)
      _ = Fintype.card F := by simp
  have hall : ∑ ψ : Xm F m, kummerSsum D ψ
      = kummerSsum D (1 : Xm F m)
        + ∑ ψ ∈ (Finset.univ : Finset (Xm F m)).erase 1, kummerSsum D ψ := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset (Xm F m)))
      (f := fun ψ => kummerSsum D ψ) (a := 1) (Finset.mem_univ 1)
    exact h.symm.trans (add_comm _ _)
  calc
    ((kummerAffineCurvePoints m D).card : ℂ)
        = ∑ x : F, ((kummerFiber m D x).card : ℂ) := by
          exact_mod_cast card_kummerAffine_eq_sum_fiber D
    _ = ∑ x : F, ((if D.eval x = 0 then 1 else 0)
          + ∑ ψ : Xm F m, kummerChar (ψ : MulChar Fˣ ℂ) (D.eval x)) :=
        Finset.sum_congr rfl (fun x _ => hfiber x)
    _ = (∑ x : F, (if D.eval x = 0 then 1 else 0))
          + ∑ ψ : Xm F m, kummerSsum D ψ := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        rfl
    _ = Fintype.card F
          + ∑ ψ ∈ (Finset.univ : Finset (Xm F m)).erase 1, kummerSsum D ψ := by
        rw [hall]
        linear_combination hZ

/-- 非零标量扭曲把特征和乘以 `χ(a)`。 -/
theorem kummerSsum_C_mul (D : F[X]) (ψ : Xm F m) {a : F} (ha : a ≠ 0) :
    kummerSsum (C a * D) ψ = kummerChar (ψ : MulChar Fˣ ℂ) a * kummerSsum D ψ := by
  unfold kummerSsum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [eval_mul, eval_C, map_mul]

/-- 单位群乘法特征值的复模长为 `1`。 -/
theorem norm_kummerChar_units (χ : MulChar Fˣ ℂ) (a : Fˣ) : ‖χ a‖ = 1 := by
  have hc : χ ^ Fintype.card Fˣˣ = 1 := MulChar.pow_card_eq_one χ
  have ha := congrArg (fun η : MulChar Fˣ ℂ => η a) hc
  rw [MulChar.pow_apply' _ Fintype.card_ne_zero,
    MulChar.one_apply (Group.isUnit a)] at ha
  have hnorm : ‖χ a‖ ^ Fintype.card Fˣˣ = 1 := by
    rw [← Complex.norm_pow, ha]
    norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnorm

/-- `m` 阶特征群在 `Fˣ` 上的正交关系。 -/
theorem sum_mul_inv_kummerChar (ψ χ : Xm F m) :
    ∑ a : Fˣ, (ψ : MulChar Fˣ ℂ)⁻¹ a * (χ : MulChar Fˣ ℂ) a
      = if χ = ψ then (Fintype.card Fˣ : ℂ) else 0 := by
  classical
  by_cases hχψ : χ = ψ
  · subst χ
    rw [if_pos rfl]
    calc
      ∑ a : Fˣ, (ψ : MulChar Fˣ ℂ)⁻¹ a * (ψ : MulChar Fˣ ℂ) a
          = ∑ _a : Fˣ, (1 : ℂ) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [MulChar.inv_apply_eq_inv', inv_mul_cancel₀]
            have hnorm : ‖(ψ : MulChar Fˣ ℂ) a‖ = 1 := norm_kummerChar_units _ a
            intro hz
            rw [hz] at hnorm
            norm_num at hnorm
      _ = Fintype.card Fˣ := by simp
  · rw [if_neg hχψ]
    let η : MulChar Fˣ ℂ := (ψ : MulChar Fˣ ℂ)⁻¹ * (χ : MulChar Fˣ ℂ)
    have hη : η ≠ 1 := by
      intro h
      apply hχψ
      apply Subtype.ext
      have h' : (χ : MulChar Fˣ ℂ) * (ψ : MulChar Fˣ ℂ)⁻¹ = 1 := by
        simpa only [η, mul_comm] using h
      exact (mul_inv_eq_one).mp h'
    have hsum : ∑ a : Fˣ, η a = 0 := MulChar.sum_eq_zero_of_ne_one hη
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro a _
    exact MulChar.mul_apply _ _ a

/-- 实偏差的绝对值总量：上界 `B`、总和为零给出 `∑|δ|≤2nBQ`。 -/
theorem sum_abs_deviation_le_two_mul_card_mul
    {ι : Type*} [Fintype ι] (δ : ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hup : ∀ i, δ i ≤ B) (hzero : ∑ i, δ i = 0) :
    ∑ i, |δ i| ≤ 2 * Fintype.card ι * B := by
  have hid : ∀ i, |δ i| = 2 * max (δ i) 0 - δ i := by
    intro i
    by_cases hi : 0 ≤ δ i
    · rw [max_eq_left hi, abs_of_nonneg hi]
      ring
    · have hi' : δ i ≤ 0 := by linarith
      rw [max_eq_right hi', abs_of_nonpos hi']
      ring
  calc
    ∑ i, |δ i| = ∑ i, (2 * max (δ i) 0 - δ i) :=
      Finset.sum_congr rfl (fun i _ => hid i)
    _ = 2 * ∑ i, max (δ i) 0 - ∑ i, δ i := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 2 * ∑ i, max (δ i) 0 := by rw [hzero, sub_zero]
    _ ≤ 2 * ∑ _i : ι, B := by
      gcongr with i
      exact max_le (hup i) hB
    _ = 2 * Fintype.card ι * B := by simp; ring

/-- **统一扭曲上界到特征和上界的傅里叶反演**。

若每个 `C(a)D`（`a∈Fˣ`）的仿射点数至多 `#F+B`，
则每个非平凡 `χ∈Xm` 满足 `‖Sχ(D)‖≤2B`。 -/
theorem norm_kummerSsum_le_of_twist_card_le
    (hm0 : 0 < m) (hm : m ∣ Fintype.card F - 1)
    (D : F[X]) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ a : Fˣ, ((kummerAffineCurvePoints m (C (a : F) * D)).card : ℝ)
      ≤ Fintype.card F + B)
    (χ : Xm F m) (hχ : χ ≠ 1) :
    ‖kummerSsum D χ‖ ≤ 2 * B := by
  classical
  let U : Finset (Xm F m) := (Finset.univ : Finset (Xm F m)).erase 1
  let δ : Fˣ → ℝ := fun a =>
    ((kummerAffineCurvePoints m (C (a : F) * D)).card : ℝ) - Fintype.card F
  have hχU : χ ∈ U := Finset.mem_erase.mpr ⟨hχ, Finset.mem_univ _⟩
  have hdev : ∀ a : Fˣ, ((δ a : ℂ) =
      ∑ ψ ∈ U, (ψ : MulChar Fˣ ℂ) a * kummerSsum D ψ) := by
    intro a
    have hc := kummerAffine_card_eq_card_add_sum_nontrivial hm0 hm (C (a : F) * D)
    have hsum : ∑ ψ ∈ U, kummerSsum (C (a : F) * D) ψ
        = ∑ ψ ∈ U, (ψ : MulChar Fˣ ℂ) a * kummerSsum D ψ := by
      apply Finset.sum_congr rfl
      intro ψ _
      exact (kummerSsum_C_mul D ψ (Units.ne_zero a)).trans (by
        rw [kummerChar_apply_unit])
    rw [hsum] at hc
    have hc' : ((kummerAffineCurvePoints m (C (a : F) * D)).card : ℂ)
        - (Fintype.card F : ℂ) = ∑ ψ ∈ U, (ψ : MulChar Fˣ ℂ) a * kummerSsum D ψ := by
      rw [hc]
      ring
    simpa [δ] using hc'
  have hsumδ : ∑ a : Fˣ, δ a = 0 := by
    have hc : ∑ a : Fˣ, (δ a : ℂ) = 0 := by
      calc
        ∑ a : Fˣ, (δ a : ℂ) = ∑ a : Fˣ, ∑ ψ ∈ U,
            (ψ : MulChar Fˣ ℂ) a * kummerSsum D ψ :=
          Finset.sum_congr rfl (fun a _ => hdev a)
        _ = ∑ ψ ∈ U, (∑ a : Fˣ, (ψ : MulChar Fˣ ℂ) a) * kummerSsum D ψ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro ψ _
          rw [Finset.sum_mul]
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro ψ hψ
          have hψne : (ψ : MulChar Fˣ ℂ) ≠ 1 := by
            intro h
            have : ψ = 1 := Subtype.ext h
            exact (Finset.mem_erase.mp hψ).1 this
          rw [MulChar.sum_eq_zero_of_ne_one hψne, zero_mul]
    exact_mod_cast hc
  have hfourier : ∑ a : Fˣ, (χ : MulChar Fˣ ℂ)⁻¹ a * (δ a : ℂ)
      = (Fintype.card Fˣ : ℂ) * kummerSsum D χ := by
    calc
      ∑ a : Fˣ, (χ : MulChar Fˣ ℂ)⁻¹ a * (δ a : ℂ)
          = ∑ a : Fˣ, ∑ ψ ∈ U,
              (χ : MulChar Fˣ ℂ)⁻¹ a * (ψ : MulChar Fˣ ℂ) a * kummerSsum D ψ := by
            apply Finset.sum_congr rfl
            intro a _
            rw [hdev a, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ψ _
            ring
      _ = ∑ ψ ∈ U, (∑ a : Fˣ,
              (χ : MulChar Fˣ ℂ)⁻¹ a * (ψ : MulChar Fˣ ℂ) a)
            * kummerSsum D ψ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro ψ _
          rw [Finset.sum_mul]
      _ = ∑ ψ ∈ U, (if ψ = χ then (Fintype.card Fˣ : ℂ) else 0)
            * kummerSsum D ψ := by
          apply Finset.sum_congr rfl
          intro ψ _
          rw [sum_mul_inv_kummerChar χ ψ]
      _ = (Fintype.card Fˣ : ℂ) * kummerSsum D χ := by
          rw [Finset.sum_eq_single χ]
          · rw [if_pos rfl]
          · intro ψ _ hψne
            rw [if_neg hψne, zero_mul]
          · intro hnot
            exact False.elim (hnot hχU)
  have hδle : ∀ a : Fˣ, δ a ≤ B := by
    intro a
    have h := hbound a
    dsimp [δ]
    linarith
  have hubs := sum_abs_deviation_le_two_mul_card_mul δ B hB hδle hsumδ
  have htri : ‖∑ a : Fˣ, (χ : MulChar Fˣ ℂ)⁻¹ a * (δ a : ℂ)‖
      ≤ ∑ a : Fˣ, |δ a| := by
    calc
      ‖∑ a : Fˣ, (χ : MulChar Fˣ ℂ)⁻¹ a * (δ a : ℂ)‖
          ≤ ∑ a : Fˣ, ‖(χ : MulChar Fˣ ℂ)⁻¹ a * (δ a : ℂ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ a : Fˣ, |δ a| := by
        apply Finset.sum_le_sum
        intro a _
        rw [norm_mul]
        have hinv : ‖(χ : MulChar Fˣ ℂ)⁻¹ a‖ = 1 := by
          rw [MulChar.inv_apply_eq_inv', norm_inv, norm_kummerChar_units]
          norm_num
        rw [hinv, one_mul]
        simp
  rw [hfourier, norm_mul, Complex.norm_natCast] at htri
  have hcardpos : 0 < Fintype.card Fˣ := Fintype.card_pos
  have hmain : (Fintype.card Fˣ : ℝ) * ‖kummerSsum D χ‖
      ≤ 2 * Fintype.card Fˣ * B := by
    calc
      (Fintype.card Fˣ : ℝ) * ‖kummerSsum D χ‖ ≤ ∑ a : Fˣ, |δ a| := by
        simpa using htri
      _ ≤ 2 * Fintype.card Fˣ * B := by simpa using hubs
  have hcposReal : (0 : ℝ) < Fintype.card Fˣ := by exact_mod_cast hcardpos
  have hcancel : 2 * B = 2 * B := rfl
  nlinarith [mul_pos hcposReal (show 0 < 2 by norm_num)]

/-- 非零常数倍不改变多项式次数。 -/
theorem kummerNatDegree_C_mul {a : F} (ha : a ≠ 0) (D : F[X]) :
    (C a * D).natDegree = D.natDegree := by
  by_cases hD : D = 0
  · subst D; simp
  · rw [Polynomial.natDegree_mul ((Polynomial.C_ne_zero).mpr ha) hD]
    simp

/-- **显式参数下的非平凡 Kummer 特征和平方根界**。 -/
theorem kummerSsum_le_sqrt_of_tower_multiple
    {m d g Ag s k : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.natDegree = d) (hd1 : 1 ≤ d)
    (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1))
    (hcop : Nat.Coprime p m) (hL : 0 < Nat.totient m)
    (hs : s = Nat.totient m * k) (hk : 2 ≤ k)
    (hgpow : g ≤ p ^ (s - 2 * Nat.totient m))
    (hcard : Fintype.card F = p ^ (2 * s))
    (χ : Xm F m) (hχ : χ ≠ 1) :
    ‖kummerSsum D χ‖
      ≤ 2 * (((((m - 1) * d + m * g) * p ^ (2 * Nat.totient m) + 1 : ℕ) : ℝ))
          * Real.sqrt (Fintype.card F) + 2 * d := by
  let C0 : ℕ := ((m - 1) * d + m * g) * p ^ (2 * Nat.totient m) + 1
  have hm0 : 0 < m := by omega
  have hdT : ∀ a : Fˣ, (C (a : F) * D).natDegree = d := by
    intro a
    rw [kummerNatDegree_C_mul (Units.ne_zero a), hD]
  have hbound : ∀ a : Fˣ,
      ((kummerAffineCurvePoints m (C (a : F) * D)).card : ℝ)
        ≤ Fintype.card F + ((C0 : ℝ) * Real.sqrt (Fintype.card F) + d) := by
    intro a
    have h := kummerPointCount_le_sqrt_tower_multiple (F := F) p (hdT a) hd1 hco hm
      hg hg1 hAg hcop hL hs hk hgpow hcard
    have hC0 : (C0 : ℝ) = (((m - 1) * d + m * g) * p ^ (2 * Nat.totient m) + 1 : ℕ) := by
      rfl
    rw [hC0]
    linarith
  have hmDvd : m ∣ Fintype.card F - 1 := by
    have h2s : Nat.totient m ∣ 2 * s := by
      refine ⟨2 * k, ?_⟩
      rw [hs]; ring
    have h := dvd_pow_sub_one_of_totient_dvd (p := p) (m := m) (a := 2 * s) hcop h2s
    rw [hcard]
    exact h
  have hBnonneg : 0 ≤ (C0 : ℝ) * Real.sqrt (Fintype.card F) + d := by
    have hC0 : (0 : ℝ) ≤ C0 := by positivity
    have hs : 0 ≤ Real.sqrt (Fintype.card F) := Real.sqrt_nonneg _
    positivity
  have hchar := norm_kummerSsum_le_of_twist_card_le hm0 hmDvd D hBnonneg hbound χ hχ
  have hC0 : (C0 : ℝ) = (((m - 1) * d + m * g) * p ^ (2 * Nat.totient m) + 1 : ℕ) := by
    rfl
  rw [hC0] at hchar
  linarith

end Kummer
end FormalDerivativeRiemann
