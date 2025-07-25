import FormalDerivative.Algebra.FunctionFieldRatFuncInfinity
import FormalDerivative.Algebra.FunctionFieldWronskianMultiplicity
import FormalDerivative.Algebra.FunctionFieldLocalBound

/-!
# 有理函数域的 Mason 数据与有限位置局部界

本文件把 Mason–Stothers 的抽象装配在 `K = F(X)` 上具体化。给定 `a + b = c` 与三者非零，
用 `RatFunc.num`/`denom` 取公共分母

`D = denom a · denom b · denom c`，

分子为 `A = num a · denom b · denom c`（`B, C` 同理），则 `A + B = C` 且

`a = A/D, b = B/D, c = C/D`。

取 Wronskian `W = (A'·B − A·B')/D²`。有限位置 `P_p`（不可约 `p`）处的局部界来自
多项式重数下界（`FunctionFieldWronskianMultiplicity`）：
等重数时 `2k ≤ mult W`，否则 `max + min − 1 ≤ mult W`。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

variable {F : Type*} [Field F]

/-! ## Mason 数据 -/

/-- 公共分母。 -/
noncomputable def masonD (a b c : RatFunc F) : Polynomial F :=
  RatFunc.denom a * RatFunc.denom b * RatFunc.denom c

/-- `a` 的分子（公共分母下）。 -/
noncomputable def masonA (a b c : RatFunc F) : Polynomial F :=
  RatFunc.num a * RatFunc.denom b * RatFunc.denom c

/-- `b` 的分子（公共分母下）。 -/
noncomputable def masonB (a b c : RatFunc F) : Polynomial F :=
  RatFunc.num b * RatFunc.denom a * RatFunc.denom c

/-- `c` 的分子（公共分母下）。 -/
noncomputable def masonC (a b c : RatFunc F) : Polynomial F :=
  RatFunc.num c * RatFunc.denom a * RatFunc.denom b

/-- Wronskian 的分子。 -/
noncomputable def masonWNum (a b c : RatFunc F) : Polynomial F :=
  Polynomial.derivative (masonA a b c) * masonB a b c -
    masonA a b c * Polynomial.derivative (masonB a b c)

/-- Mason 的 Wronskian：`W = W_num / D²`。 -/
noncomputable def masonW (a b c : RatFunc F) : RatFunc F :=
  algebraMap (Polynomial F) (RatFunc F) (masonWNum a b c) /
    (algebraMap (Polynomial F) (RatFunc F) (masonD a b c)) ^ 2

theorem masonD_ne_zero (a b c : RatFunc F) : masonD a b c ≠ 0 :=
  mul_ne_zero (mul_ne_zero (RatFunc.denom_ne_zero a) (RatFunc.denom_ne_zero b))
    (RatFunc.denom_ne_zero c)

theorem algebraMap_ne_zero_of_ne_zero {f : Polynomial F} (hf : f ≠ 0) :
    algebraMap (Polynomial F) (RatFunc F) f ≠ 0 := by
  simpa using (IsFractionRing.injective (Polynomial F) (RatFunc F)).ne hf

theorem masonA_eq (a b c : RatFunc F) :
    a = algebraMap (Polynomial F) (RatFunc F) (masonA a b c) /
      algebraMap (Polynomial F) (RatFunc F) (masonD a b c) := by
  rw [masonA, masonD, map_mul, map_mul, map_mul, map_mul]
  conv_lhs => rw [← RatFunc.num_div_denom a]
  have h1 : algebraMap (Polynomial F) (RatFunc F) (RatFunc.denom a) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (RatFunc.denom_ne_zero a)
  have h2 : algebraMap (Polynomial F) (RatFunc F) (RatFunc.denom b) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (RatFunc.denom_ne_zero b)
  have h3 : algebraMap (Polynomial F) (RatFunc F) (RatFunc.denom c) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (RatFunc.denom_ne_zero c)
  field_simp

theorem masonB_eq (a b c : RatFunc F) :
    b = algebraMap (Polynomial F) (RatFunc F) (masonB a b c) /
      algebraMap (Polynomial F) (RatFunc F) (masonD a b c) := by
  rw [masonB, masonD, map_mul, map_mul, map_mul, map_mul]
  conv_lhs => rw [← RatFunc.num_div_denom b]
  have h1 : algebraMap (Polynomial F) (RatFunc F) (RatFunc.denom a) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (RatFunc.denom_ne_zero a)
  have h2 : algebraMap (Polynomial F) (RatFunc F) (RatFunc.denom b) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (RatFunc.denom_ne_zero b)
  have h3 : algebraMap (Polynomial F) (RatFunc F) (RatFunc.denom c) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (RatFunc.denom_ne_zero c)
  field_simp

theorem masonC_eq (a b c : RatFunc F) :
    c = algebraMap (Polynomial F) (RatFunc F) (masonC a b c) /
      algebraMap (Polynomial F) (RatFunc F) (masonD a b c) := by
  rw [masonC, masonD, map_mul, map_mul, map_mul, map_mul]
  conv_lhs => rw [← RatFunc.num_div_denom c]
  have h1 : algebraMap (Polynomial F) (RatFunc F) (RatFunc.denom a) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (RatFunc.denom_ne_zero a)
  have h2 : algebraMap (Polynomial F) (RatFunc F) (RatFunc.denom b) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (RatFunc.denom_ne_zero b)
  have h3 : algebraMap (Polynomial F) (RatFunc F) (RatFunc.denom c) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (RatFunc.denom_ne_zero c)
  field_simp

/-- 公共分母下的加法关系。 -/
theorem masonA_add_masonB {a b c : RatFunc F} (h : a + b = c) :
    masonA a b c + masonB a b c = masonC a b c := by
  have hinj := IsFractionRing.injective (Polynomial F) (RatFunc F)
  apply hinj
  have hD : algebraMap (Polynomial F) (RatFunc F) (masonD a b c) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (masonD_ne_zero a b c)
  have hA : algebraMap (Polynomial F) (RatFunc F) (masonA a b c) =
      a * algebraMap (Polynomial F) (RatFunc F) (masonD a b c) :=
    (div_eq_iff hD).mp (masonA_eq a b c).symm
  have hB : algebraMap (Polynomial F) (RatFunc F) (masonB a b c) =
      b * algebraMap (Polynomial F) (RatFunc F) (masonD a b c) :=
    (div_eq_iff hD).mp (masonB_eq a b c).symm
  have hC : algebraMap (Polynomial F) (RatFunc F) (masonC a b c) =
      c * algebraMap (Polynomial F) (RatFunc F) (masonD a b c) :=
    (div_eq_iff hD).mp (masonC_eq a b c).symm
  rw [map_add, hA, hB, hC, ← h]
  ring

/-- Wronskian 非零。 -/
theorem masonW_ne_zero {a b c : RatFunc F} (hW : masonWNum a b c ≠ 0) :
    masonW a b c ≠ 0 := by
  have hD : algebraMap (Polynomial F) (RatFunc F) (masonD a b c) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (masonD_ne_zero a b c)
  have hden : (algebraMap (Polynomial F) (RatFunc F) (masonD a b c)) ^ 2 ≠ 0 := pow_ne_zero _ hD
  have hnum : algebraMap (Polynomial F) (RatFunc F) (masonWNum a b c) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero hW
  intro h
  have h' : algebraMap (Polynomial F) (RatFunc F) (masonWNum a b c) = 0 := by
    have h2 := congrArg
      (fun z : RatFunc F => z * (algebraMap (Polynomial F) (RatFunc F) (masonD a b c)) ^ 2) h
    simp only [masonW, div_mul_cancel₀ _ hden, zero_mul] at h2
    exact h2
  exact hnum h'

/-- 有限位置处的阶：商的阶等于重数之差。 -/
theorem placeOrder_div_finitePlace {p : Polynomial F} (hp : Irreducible p) {A D : Polynomial F}
    (hA : A ≠ 0) (hD : D ≠ 0) :
    placeOrder F (RatFunc F) (finitePlaceOfIrreducible F p hp)
        (algebraMap (Polynomial F) (RatFunc F) A / algebraMap (Polynomial F) (RatFunc F) D) =
      (multiplicity p A : ℤ) - (multiplicity p D : ℤ) := by
  have hAK : algebraMap (Polynomial F) (RatFunc F) A ≠ 0 := algebraMap_ne_zero_of_ne_zero hA
  have hDK : algebraMap (Polynomial F) (RatFunc F) D ≠ 0 := algebraMap_ne_zero_of_ne_zero hD
  rw [div_eq_mul_inv, placeOrder_mul F (RatFunc F) _ hAK (inv_ne_zero hDK), placeOrder_inv,
    placeOrder_finitePlaceOfIrreducible F hp hA, placeOrder_finitePlaceOfIrreducible F hp hD]
  ring

/-- 有限位置处的阶：商的平方的逆的阶。 -/
theorem placeOrder_inv_sq_finitePlace {p : Polynomial F} (hp : Irreducible p) {D : Polynomial F}
    (hD : D ≠ 0) :
    placeOrder F (RatFunc F) (finitePlaceOfIrreducible F p hp)
        ((algebraMap (Polynomial F) (RatFunc F) D) ^ 2)⁻¹ =
      -2 * (multiplicity p D : ℤ) := by
  have hDK : algebraMap (Polynomial F) (RatFunc F) D ≠ 0 := algebraMap_ne_zero_of_ne_zero hD
  rw [sq, mul_inv, placeOrder_mul F (RatFunc F) _ (inv_ne_zero hDK) (inv_ne_zero hDK),
    placeOrder_inv, placeOrder_finitePlaceOfIrreducible F hp hD]
  ring

/-- 整数最值的平移。 -/
theorem int_max_shift (k l m d : ℤ) :
    max (k - d) (max (l - d) (m - d)) = max k (max l m) - d := by
  simp only [max_def]
  split_ifs <;> omega

/-- 整数最小值的平移。 -/
theorem int_min_shift (k l m d : ℤ) :
    min (k - d) (min (l - d) (m - d)) = min k (min l m) - d := by
  simp only [min_def]
  split_ifs <;> omega

/-- 有限位置处局部下界除子的逐点值。 -/
theorem localBoundDivisor_finitePlace_value (P : FinitePlace F (RatFunc F)) {a b c : RatFunc F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    localBoundDivisor F (RatFunc F) a b c (Sum.inl P) =
      max (placeOrder F (RatFunc F) P a)
          (max (placeOrder F (RatFunc F) P b) (placeOrder F (RatFunc F) P c)) +
        min (placeOrder F (RatFunc F) P a)
          (min (placeOrder F (RatFunc F) P b) (placeOrder F (RatFunc F) P c)) -
        (if placeOrder F (RatFunc F) P a = placeOrder F (RatFunc F) P b ∧
          placeOrder F (RatFunc F) P b = placeOrder F (RatFunc F) P c then (0 : ℤ) else 1) := by
  simp only [localBoundDivisor, Finsupp.add_apply, Finsupp.neg_apply,
    divisorMax_apply, divisorMin_apply, divisorRadical_apply,
    trueDivisorFinsupp_inl, divisorSpread_eq_zero_iff,
    principalDivisor_eq_placeOrder F (RatFunc F) P ha,
    principalDivisor_eq_placeOrder F (RatFunc F) P hb,
    principalDivisor_eq_placeOrder F (RatFunc F) P hc]
  ring

/-- Mason 有限位置局部界的整数算术核心。 -/
theorem mason_int_arith {k l m d w : ℤ}
    (h1 : k = l → l = m → 2 * k ≤ w)
    (h2 : max k (max l m) + min k (min l m) - 1 ≤ w) :
    max (k - d) (max (l - d) (m - d)) + min (k - d) (min (l - d) (m - d)) -
      (if k - d = l - d ∧ l - d = m - d then (0 : ℤ) else 1) ≤ w - 2 * d := by
  by_cases hkl : k = l
  · by_cases hlm : l = m
    · subst hkl
      subst hlm
      have hc : k - d = k - d ∧ k - d = k - d := ⟨rfl, rfl⟩
      rw [if_pos hc]
      simp only [max_self, min_self]
      linarith [h1 rfl rfl]
    · have hc : ¬ (k - d = l - d ∧ l - d = m - d) := by
        rintro ⟨h1', h2'⟩
        exact hlm (by linarith)
      rw [if_neg hc, int_max_shift, int_min_shift]
      linarith
  · have hc : ¬ (k - d = l - d ∧ l - d = m - d) := by
      rintro ⟨h1', h2'⟩
      exact hkl (by linarith)
    rw [if_neg hc, int_max_shift, int_min_shift]
    linarith

/-- **有限位置局部界**：`p` 对应的位置处 Mason 局部不等式成立。 -/
theorem finitePlace_localBound {a b c : RatFunc F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a + b = c) (hW : masonWNum a b c ≠ 0)
    {p : Polynomial F} (hp : Irreducible p) :
    localBoundDivisor F (RatFunc F) a b c (Sum.inl (finitePlaceOfIrreducible F p hp)) ≤
      placeOrder F (RatFunc F) (finitePlaceOfIrreducible F p hp) (masonW a b c) := by
  classical
  have hD0 : masonD a b c ≠ 0 := masonD_ne_zero a b c
  have hA0 : masonA a b c ≠ 0 := by
    intro h0
    apply ha
    rw [masonA_eq a b c, h0, map_zero, zero_div]
  have hB0 : masonB a b c ≠ 0 := by
    intro h0
    apply hb
    rw [masonB_eq a b c, h0, map_zero, zero_div]
  have hC0 : masonC a b c ≠ 0 := by
    intro h0
    apply hc
    rw [masonC_eq a b c, h0, map_zero, zero_div]
  -- 各阶的展开
  have horda : placeOrder F (RatFunc F) (finitePlaceOfIrreducible F p hp) a =
      (multiplicity p (masonA a b c) : ℤ) - (multiplicity p (masonD a b c) : ℤ) := by
    conv_lhs => rw [masonA_eq a b c]
    exact placeOrder_div_finitePlace hp hA0 hD0
  have hordb : placeOrder F (RatFunc F) (finitePlaceOfIrreducible F p hp) b =
      (multiplicity p (masonB a b c) : ℤ) - (multiplicity p (masonD a b c) : ℤ) := by
    conv_lhs => rw [masonB_eq a b c]
    exact placeOrder_div_finitePlace hp hB0 hD0
  have hordc : placeOrder F (RatFunc F) (finitePlaceOfIrreducible F p hp) c =
      (multiplicity p (masonC a b c) : ℤ) - (multiplicity p (masonD a b c) : ℤ) := by
    conv_lhs => rw [masonC_eq a b c]
    exact placeOrder_div_finitePlace hp hC0 hD0
  have hordW : placeOrder F (RatFunc F) (finitePlaceOfIrreducible F p hp) (masonW a b c) =
      (multiplicity p (masonWNum a b c) : ℤ) - 2 * (multiplicity p (masonD a b c) : ℤ) := by
    rw [masonW, div_eq_mul_inv,
      placeOrder_mul F (RatFunc F) _
        (algebraMap_ne_zero_of_ne_zero hW)
        (inv_ne_zero (pow_ne_zero 2 (algebraMap_ne_zero_of_ne_zero hD0))),
      placeOrder_finitePlaceOfIrreducible F hp hW,
      placeOrder_inv_sq_finitePlace hp hD0]
    ring
  -- 局部界除子的逐点值
  rw [localBoundDivisor_finitePlace_value (finitePlaceOfIrreducible F p hp) ha hb hc]
  rw [horda, hordb, hordc, hordW]
  -- 现在是纯整数不等式；用重数记号缩写
  set k : ℕ := multiplicity p (masonA a b c) with hk
  set l : ℕ := multiplicity p (masonB a b c) with hl
  set m : ℕ := multiplicity p (masonC a b c) with hm
  set d : ℕ := multiplicity p (masonD a b c) with hd
  set w : ℕ := multiplicity p (masonWNum a b c) with hw
  have h2 : max (k : ℤ) (max (l : ℤ) (m : ℤ)) + min (k : ℤ) (min (l : ℤ) (m : ℤ)) - 1 ≤
      (w : ℤ) := by
    have h := polynomial_multiplicity_wronskian_ge_sub_one hp (masonA_add_masonB h) hW hC0
    have hfold : multiplicity p (Polynomial.derivative (masonA a b c) * masonB a b c -
        masonA a b c * Polynomial.derivative (masonB a b c)) = w := hw.symm
    rw [hfold, ← hk, ← hl, ← hm] at h
    have h' : ((max k (max l m) + min k (min l m) : ℕ) : ℤ) ≤ ((w + 1 : ℕ) : ℤ) := by
      exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_max, Nat.cast_max, Nat.cast_min, Nat.cast_min,
      Nat.cast_add, Nat.cast_one] at h'
    linarith
  have h1 : (k : ℤ) = (l : ℤ) → (l : ℤ) = (m : ℤ) → 2 * (k : ℤ) ≤ (w : ℤ) := by
    intro hkl hlm
    have hkl' : k = l := Nat.cast_inj.mp hkl
    have h := polynomial_multiplicity_wronskian_ge_two hp hW (by rw [← hk, ← hl]; exact hkl')
    have hfold : multiplicity p (Polynomial.derivative (masonA a b c) * masonB a b c -
        masonA a b c * Polynomial.derivative (masonB a b c)) = w := hw.symm
    rw [hfold, ← hk] at h
    exact_mod_cast h
  exact mason_int_arith h1 h2

end

end FormalDerivative
