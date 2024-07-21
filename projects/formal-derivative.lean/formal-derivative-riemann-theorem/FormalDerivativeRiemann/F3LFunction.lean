import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

import FormalDerivativeRiemann.F3Quadratic

/-!
# 𝔽₃ 上 L 函数的整体抵消：`deg L ≤ 2`

本文件实现 [10 计划](../../../../规划设计/formal-derivative/10-RH从有限域二次特征起步.md)
第二步“加法给出抵消”的整体版本。

`n ≥ 3` 次首一多项式与 `(高阶系数, 余式)` 一一对应：`f = (T³ - T) · g + r`，
其中 `g` 首一 `n - 3` 次、`deg r < 3`（`monicDeg` 的参数化）。
特征 `quadChar` 只依赖余式（`quadChar_monicDeg`），
而全体次数 `< 3` 的余式上特征和为零（`sum_quadChar_lowPart`）。
于是每一阶 `n ≥ 3` 的首一多项式特征和都是 `0`：

`∑_{b, p} χ(monicDeg n b p) = 3^{n-3} · ∑_p χ(lowPart p) = 0`。

这正是 `L(u) = ∑_{f 首一} χ(f) u^{deg f}` 至多二次的来源。
`monicDeg_injective` 与 `monicDeg_surjective` 说明该参数化恰好取遍全体
`n` 次首一多项式，不重不漏。

边界：本文件不含 `uL'/L` 的读数与 `L = 1 + 3u²` 的确定，归 `F3Readings`。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial

/-! ## 首一多项式的系数参数化 -/

/-- 首一 `n` 次多项式：`X^n + ∑_{i<n} a_i X^i`。 -/
noncomputable def monicOf (n : ℕ) (a : Fin n → ZMod 3) : (ZMod 3)[X] :=
  X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

/-- `monicOf` 的低阶部分求和公式。 -/
theorem coeff_sum_monicOf (n : ℕ) (a : Fin n → ZMod 3) (k : ℕ) :
    (∑ i : Fin n, C (a i) * X ^ (i : ℕ)).coeff k =
      if h : k < n then a ⟨k, h⟩ else 0 := by
  classical
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
  rcases Nat.lt_or_ge k n with hlt | hge
  · rw [dif_pos hlt]
    have key : ∀ i : Fin n, (if k = (i : ℕ) then a i else (0 : ZMod 3))
        = (if i = ⟨k, hlt⟩ then a ⟨k, hlt⟩ else 0) := by
      intro i
      rcases Decidable.em ((i : ℕ) = k) with he | he
      · have hi : i = ⟨k, hlt⟩ := Fin.ext he
        subst hi
        simp
      · rw [if_neg (fun hh => he hh.symm),
          if_neg (fun hh => he (congrArg Fin.val hh))]
    rw [Finset.sum_congr rfl (fun i _ => key i)]
    rw [Finset.sum_ite_eq']
    simp
  · rw [dif_neg (by omega : ¬(k < n))]
    rw [Finset.sum_eq_zero]
    intro i _
    rw [if_neg]
    intro he
    omega

/-- `monicOf` 的系数：`n` 处为 `1`，`i < n` 处为 `a i`，更高处为零。 -/
theorem coeff_monicOf (n : ℕ) (a : Fin n → ZMod 3) (k : ℕ) :
    (monicOf n a).coeff k =
      if h : k = n then 1
      else if h' : k < n then a ⟨k, h'⟩
      else 0 := by
  unfold monicOf
  rw [coeff_add, coeff_sum_monicOf, coeff_X_pow]
  rcases Nat.lt_trichotomy k n with hlt | heq | hgt
  · rw [if_neg (by omega : ¬(k = n)), dif_neg (by omega : ¬(k = n)), dif_pos hlt]
    simp
  · rw [if_pos heq, dif_neg (by omega : ¬(k < n)), dif_pos heq]
    simp
  · rw [if_neg (by omega : ¬(k = n)), dif_neg (by omega : ¬(k = n)),
      dif_neg (by omega : ¬(k < n))]
    simp

/-- `monicOf n a` 的次数为 `n`。 -/
theorem natDegree_monicOf (n : ℕ) (a : Fin n → ZMod 3) :
    (monicOf n a).natDegree = n := by
  have hc : (monicOf n a).coeff n = 1 := by
    rw [coeff_monicOf]
    simp
  have hle : n ≤ (monicOf n a).natDegree :=
    le_natDegree_of_ne_zero (by rw [hc]; norm_num)
  have hge : (monicOf n a).natDegree ≤ n := by
    unfold monicOf
    have h1 : (∑ i : Fin n, C (a i) * X ^ (i : ℕ)).natDegree ≤ n := by
      calc _ ≤ Finset.sup Finset.univ (fun i : Fin n => (C (a i) * X ^ (i : ℕ)).natDegree) :=
            natDegree_sum_le _ _
        _ ≤ n := Finset.sup_le fun i _ => by
            have := natDegree_C_mul_X_pow_le (a i) (i : ℕ)
            omega
    calc (X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)).natDegree
        ≤ max (natDegree (X ^ n)) ((∑ i : Fin n, C (a i) * X ^ (i : ℕ)).natDegree) :=
          natDegree_add_le _ _
      _ ≤ n := by
          rw [Nat.max_le, natDegree_X_pow]
          exact ⟨le_refl n, h1⟩
  exact Nat.le_antisymm hge hle

/-- `monicOf n a` 首一。 -/
theorem monic_monicOf (n : ℕ) (a : Fin n → ZMod 3) : Monic (monicOf n a) := by
  show (monicOf n a).coeff (monicOf n a).natDegree = 1
  rw [natDegree_monicOf n a, coeff_monicOf]
  simp

/-- 首一 `n` 次多项式由其低阶系数唯一决定。 -/
theorem eq_monicOf (p : (ZMod 3)[X]) (n : ℕ) (hp : Monic p) (hn : p.natDegree = n) :
    p = monicOf n (fun i => p.coeff i) := by
  ext k
  rw [coeff_monicOf]
  rcases Nat.lt_trichotomy k n with hlt | heq | hgt
  · rw [dif_neg (by omega : ¬(k = n)), dif_pos hlt]
  · rw [dif_pos heq]
    subst heq
    rw [← hn]
    exact coeff_natDegree.trans hp
  · rw [dif_neg (by omega : ¬(k = n)), dif_neg (by omega : ¬(k < n))]
    exact coeff_eq_zero_of_natDegree_lt (by omega : k > p.natDegree)

/-- 系数相同的首一多项式相等。 -/
theorem monicOf_injective (n : ℕ) :
    Function.Injective (monicOf n) := by
  intro a b hab
  refine funext fun i => ?_
  have := congrArg (fun p : (ZMod 3)[X] => p.coeff (i : ℕ)) hab
  rw [coeff_monicOf, coeff_monicOf] at this
  rw [dif_neg (by omega : (i : ℕ) ≠ n), dif_neg (by omega : (i : ℕ) ≠ n)] at this
  rw [dif_pos i.is_lt, dif_pos i.is_lt] at this
  simpa using this

/-! ## `M · g + r` 参数化 -/

/-- 高阶部分：`M · g`，`g` 为首一 `n - 3` 次多项式。 -/
noncomputable def highPart (n : ℕ) (b : Fin (n - 3) → ZMod 3) : (ZMod 3)[X] :=
  modulus3 * monicOf (n - 3) b

/-- 低阶部分：`p 0 + p 1 · X + p 2 · X²`。 -/
noncomputable def lowPart (p : Fin 3 → ZMod 3) : (ZMod 3)[X] :=
  C (p 0) + C (p 1) * X + C (p 2) * X ^ 2

/-- `n ≥ 3` 次首一多项式的参数化：`M · g + r`。 -/
noncomputable def monicDeg (n : ℕ) (b : Fin (n - 3) → ZMod 3) (p : Fin 3 → ZMod 3) :
    (ZMod 3)[X] :=
  highPart n b + lowPart p

theorem monicDeg_eq (n : ℕ) (b : Fin (n - 3) → ZMod 3) (p : Fin 3 → ZMod 3) :
    monicDeg n b p = highPart n b + lowPart p := rfl

/-- `M = T³ - T` 首一。 -/
theorem monic_modulus3 : Monic modulus3 := by
  unfold modulus3
  show (X ^ 3 - X : (ZMod 3)[X]).coeff (X ^ 3 - X : (ZMod 3)[X]).natDegree = 1
  rw [natDegree_X_pow_sub_X (by norm_num : 1 < (3 : ℕ))]
  rw [coeff_sub, coeff_X_pow]
  have hx : (X : (ZMod 3)[X]).coeff 3 = 0 := by
    simpa using coeff_X_pow (1 : ℕ) (3 : ℕ)
  rw [hx]
  simp

/-- `M` 的次数为 `3`。 -/
theorem natDegree_modulus3 : modulus3.natDegree = 3 :=
  natDegree_X_pow_sub_X (by norm_num : 1 < (3 : ℕ))

/-- `n ≥ 3` 时 `highPart n b` 的次数为 `n`。 -/
theorem natDegree_highPart (n : ℕ) (hn : 3 ≤ n) (b : Fin (n - 3) → ZMod 3) :
    (highPart n b).natDegree = n := by
  unfold highPart
  rw [Monic.natDegree_mul monic_modulus3 (monic_monicOf (n - 3) b)]
  rw [natDegree_modulus3, natDegree_monicOf]
  omega

/-- `highPart n b` 首一。 -/
theorem monic_highPart (n : ℕ) (b : Fin (n - 3) → ZMod 3) :
    Monic (highPart n b) :=
  Monic.mul monic_modulus3 (monic_monicOf (n - 3) b)

/-- 低阶部分次数不超过 `2`。 -/
theorem natDegree_lowPart_le (p : Fin 3 → ZMod 3) : (lowPart p).natDegree ≤ 2 := by
  unfold lowPart
  have hc : ∀ a : ZMod 3, ∀ k : ℕ, (C a * X ^ k).natDegree ≤ k := fun a k =>
    calc (C a * X ^ k).natDegree ≤ (C a).natDegree + (X ^ k).natDegree := natDegree_mul_le
      _ ≤ 0 + k := by
          gcongr
          · exact (natDegree_C a).le
          · rw [natDegree_X_pow]
      _ ≤ k := Nat.le_of_eq (Nat.zero_add k)
  calc (C (p 0) + C (p 1) * X + C (p 2) * X ^ 2).natDegree
      ≤ max ((C (p 0) + C (p 1) * X).natDegree) ((C (p 2) * X ^ 2).natDegree) :=
        natDegree_add_le _ _
    _ ≤ max 1 2 := by
        gcongr
        · calc (C (p 0) + C (p 1) * X).natDegree
              ≤ max ((C (p 0)).natDegree) ((C (p 1) * X).natDegree) := natDegree_add_le _ _
            _ ≤ max 0 1 := by
                gcongr
                · exact (natDegree_C (p 0)).le
                · simpa using hc (p 1) 1
        · exact hc (p 2) 2
    _ ≤ 2 := by simp

/-- `n ≥ 3` 时参数化多项式的次数为 `n`。 -/
theorem natDegree_monicDeg (n : ℕ) (hn : 3 ≤ n) (b : Fin (n - 3) → ZMod 3)
    (p : Fin 3 → ZMod 3) : (monicDeg n b p).natDegree = n := by
  unfold monicDeg
  have hlt : (lowPart p).natDegree < (highPart n b).natDegree := by
    rw [natDegree_highPart n hn b]
    have := natDegree_lowPart_le p
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_highPart n hn b]

/-- `n ≥ 3` 时参数化多项式首一。 -/
theorem monic_monicDeg (n : ℕ) (hn : 3 ≤ n) (b : Fin (n - 3) → ZMod 3)
    (p : Fin 3 → ZMod 3) : Monic (monicDeg n b p) := by
  show (monicDeg n b p).coeff (monicDeg n b p).natDegree = 1
  rw [natDegree_monicDeg n hn b p]
  unfold monicDeg highPart
  rw [coeff_add]
  have hlow : (lowPart p).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (by
      have h := natDegree_lowPart_le p
      omega)
  have hhigh : (modulus3 * monicOf (n - 3) b).coeff n = 1 := by
    have hnd : (modulus3 * monicOf (n - 3) b).natDegree = n := natDegree_highPart n hn b
    have h2 := coeff_natDegree (p := modulus3 * monicOf (n - 3) b)
    rw [hnd] at h2
    rw [h2]
    exact monic_highPart n b
  rw [hlow, hhigh]
  simp

/-- 特征只看到余式：`χ(monicDeg n b p) = χ(lowPart p)`。 -/
theorem quadChar_monicDeg (n : ℕ) (b : Fin (n - 3) → ZMod 3) (p : Fin 3 → ZMod 3) :
    quadChar (monicDeg n b p) = quadChar (lowPart p) := by
  unfold monicDeg highPart
  exact quadChar_mul_modulus_add (monicOf (n - 3) b) (lowPart p)

/-! ## 余式到三点取值 -/

/-- 低阶系数到三点取值：`(a₀, a₁, a₂) ↦ (a₀, a₀ + a₁ + a₂, a₀ + 2a₁ + a₂)`。 -/
noncomputable def valueMap3 (p : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 :=
  fun j => p 0 + p 1 * (j.val : ZMod 3) + p 2 * (j.val : ZMod 3) ^ 2

theorem valueMap3_zero (p : Fin 3 → ZMod 3) : valueMap3 p 0 = p 0 := by
  simp [valueMap3]

theorem valueMap3_one (p : Fin 3 → ZMod 3) : valueMap3 p 1 = p 0 + p 1 + p 2 := by
  simp [valueMap3]

theorem valueMap3_two (p : Fin 3 → ZMod 3) : valueMap3 p 2 = p 0 + 2 * p 1 + p 2 := by
  simp [valueMap3]
  have h : ((2 : ZMod 3) ^ 2) = 1 := by decide
  rw [h]
  ring

/-- `valueMap3` 双射：取值决定系数，且任意取值可达。 -/
theorem valueMap3_bijective : Function.Bijective valueMap3 :=
  ⟨fun p q hpq => by
    have h0 := congrFun hpq 0
    have h1 := congrFun hpq 1
    have h2 := congrFun hpq 2
    simp only [valueMap3_zero, valueMap3_one, valueMap3_two] at h0 h1 h2
    have h12 : p 1 = q 1 := by
      have h : 2 * p 1 - p 1 = 2 * q 1 - q 1 := by
        calc 2 * p 1 - p 1 = p 0 + 2 * p 1 + p 2 - (p 0 + p 1 + p 2) := by ring
          _ = q 0 + 2 * q 1 + q 2 - (q 0 + q 1 + q 2) := by rw [← h2, ← h1]
          _ = 2 * q 1 - q 1 := by ring
      have kp : 2 * p 1 - p 1 = p 1 := by ring
      have kq : 2 * q 1 - q 1 = q 1 := by ring
      rw [← kp, ← kq]
      exact h
    refine funext fun i => ?_
    fin_cases i
    · exact h0
    · exact h12
    · have hp2 : p 2 = (p 0 + p 1 + p 2) - p 0 - p 1 := by ring
      have hq2 : q 2 = (q 0 + q 1 + q 2) - q 0 - q 1 := by ring
      calc p 2 = (p 0 + p 1 + p 2) - p 0 - p 1 := hp2
        _ = (q 0 + q 1 + q 2) - q 0 - q 1 := by rw [h1, h0, h12]
        _ = q 2 := hq2.symm,
    fun q => ⟨fun i => if i = 0 then q 0 else if i = 1 then q 2 - q 1 else 2 * q 1 - q 0 - q 2,
      by
        funext j
        fin_cases j
        · simp [valueMap3]
        · simp [valueMap3]
          ring
        · simp [valueMap3]
          have h : ((2 : ZMod 3) ^ 2) = 1 := by decide
          rw [h]
          ring⟩⟩

/-- 低阶系数到三点取值的线性同构。 -/
noncomputable def valueEquiv3 : (Fin 3 → ZMod 3) ≃ (Fin 3 → ZMod 3) :=
  Equiv.ofBijective valueMap3 valueMap3_bijective

theorem valueEquiv3_zero (p : Fin 3 → ZMod 3) : valueEquiv3 p 0 = p 0 :=
  valueMap3_zero p

theorem valueEquiv3_one (p : Fin 3 → ZMod 3) :
    valueEquiv3 p 1 = p 0 + p 1 + p 2 :=
  valueMap3_one p

theorem valueEquiv3_two (p : Fin 3 → ZMod 3) :
    valueEquiv3 p 2 = p 0 + 2 * p 1 + p 2 :=
  valueMap3_two p

/-- `Fin 3 → α ≃ α × α × α`。 -/
noncomputable def fin3ArrowEquiv (α : Type*) : (Fin 3 → α) ≃ α × α × α where
  toFun p := (p 0, p 1, p 2)
  invFun q := fun i => if i = 0 then q.1 else if i = 1 then q.2.1 else q.2.2
  left_inv := by
    intro p
    funext i
    fin_cases i <;> simp
  right_inv := by
    intro q
    ext <;> simp

/-! ## 低阶部分上的特征和 -/

/-- `lowPart` 的特征等于三点取值上的特征乘积。 -/
theorem quadChar_lowPart (p : Fin 3 → ZMod 3) :
    quadChar (lowPart p) =
      eta3 (p 0) * eta3 (p 0 + p 1 + p 2) * eta3 (p 0 + 2 * p 1 + p 2) := by
  unfold quadChar lowPart
  have h0 : (C (p 0) + C (p 1) * X + C (p 2) * X ^ 2).eval 0 = p 0 := by simp
  have h1 : (C (p 0) + C (p 1) * X + C (p 2) * X ^ 2).eval 1 = p 0 + p 1 + p 2 := by
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
    ring
  have h2 : (C (p 0) + C (p 1) * X + C (p 2) * X ^ 2).eval 2 = p 0 + 2 * p 1 + p 2 := by
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
    have h : ((2 : ZMod 3) ^ 2) = 1 := by decide
    rw [h]
    ring
  rw [h0, h1, h2]

/-- 全体低阶余式上的特征和为零。 -/
theorem sum_quadChar_lowPart : ∑ p : Fin 3 → ZMod 3, quadChar (lowPart p) = 0 := by
  rw [Finset.sum_congr rfl (fun p _ => quadChar_lowPart p)]
  classical
  rw [Fintype.sum_equiv valueEquiv3
    (fun p : Fin 3 → ZMod 3 => eta3 (p 0) * eta3 (p 0 + p 1 + p 2) * eta3 (p 0 + 2 * p 1 + p 2))
    (fun v : Fin 3 → ZMod 3 => eta3 (v 0) * eta3 (v 1) * eta3 (v 2))
    (fun p => by
      show eta3 (p 0) * eta3 (p 0 + p 1 + p 2) * eta3 (p 0 + 2 * p 1 + p 2)
        = eta3 (valueEquiv3 p 0) * eta3 (valueEquiv3 p 1) * eta3 (valueEquiv3 p 2)
      rw [valueEquiv3_zero, valueEquiv3_one, valueEquiv3_two])]
  rw [Fintype.sum_equiv (fin3ArrowEquiv (ZMod 3))
    (fun v : Fin 3 → ZMod 3 => eta3 (v 0) * eta3 (v 1) * eta3 (v 2))
    (fun t : ZMod 3 × ZMod 3 × ZMod 3 => eta3 t.1 * eta3 t.2.1 * eta3 t.2.2)
    (fun v => rfl)]
  exact sum_eta3_prod

/-! ## 整体抵消 -/

/-- `n ≥ 3` 时全体参数化的首一多项式上的特征和为零：`L(u)` 至多二次的来源。 -/
theorem sum_quadChar_monic (n : ℕ) (_hn : 3 ≤ n) :
    ∑ x : (Fin (n - 3) → ZMod 3) × (Fin 3 → ZMod 3),
      quadChar (monicDeg n x.1 x.2) = 0 := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [quadChar_monicDeg]
  have h1 : (fun b : Fin (n - 3) → ZMod 3 =>
      ∑ p : Fin 3 → ZMod 3, quadChar (lowPart p))
      = fun b => ∑ p, (1 : ℂ) * quadChar (lowPart p) := by
    funext b
    rw [Finset.sum_congr rfl (fun p _ => (one_mul _).symm)]
  rw [h1, ← Finset.sum_mul_sum]
  rw [Finset.sum_const, nsmul_eq_mul, sum_quadChar_lowPart]
  simp

/-! ## 参数化取遍全体首一多项式 -/

/-- `M · g` 被 `M` 整除，余式次数小于 `3` 时取自身。 -/
theorem modByMonic_monicDeg (n : ℕ) (b : Fin (n - 3) → ZMod 3) (p : Fin 3 → ZMod 3) :
    (monicDeg n b p) %ₘ modulus3 = lowPart p := by
  unfold monicDeg highPart
  refine (div_modByMonic_unique (monicOf (n - 3) b) (lowPart p) monic_modulus3
    ⟨add_comm _ _, ?_⟩).2
  calc degree (lowPart p) ≤ (lowPart p).natDegree := degree_le_natDegree
    _ < 3 := by
        have hlt : (lowPart p).natDegree < 3 := by
          have := natDegree_lowPart_le p
          omega
        exact_mod_cast hlt
    _ = degree modulus3 := by
        rw [degree_eq_natDegree monic_modulus3.ne_zero, natDegree_modulus3]
        rfl

/-- 参数化是单射：`M · g + r` 的分解唯一。 -/
theorem monicDeg_injective (n : ℕ) (hn : 3 ≤ n) :
    Function.Injective
      (fun x : (Fin (n - 3) → ZMod 3) × (Fin 3 → ZMod 3) => monicDeg n x.1 x.2) := by
  intro ⟨b₁, p₁⟩ ⟨b₂, p₂⟩ hxy
  replace hxy : monicDeg n b₁ p₁ = monicDeg n b₂ p₂ := hxy
  have hmod : lowPart p₁ = lowPart p₂ := by
    have h1 := congrArg (fun f : (ZMod 3)[X] => f %ₘ modulus3) hxy
    rw [modByMonic_monicDeg, modByMonic_monicDeg] at h1
    exact h1
  have hp : p₁ = p₂ := by
    refine funext fun i => ?_
    fin_cases i
    · simpa [lowPart] using congrArg (fun f : (ZMod 3)[X] => f.coeff 0) hmod
    · simpa [lowPart] using congrArg (fun f : (ZMod 3)[X] => f.coeff 1) hmod
    · simpa [lowPart] using congrArg (fun f : (ZMod 3)[X] => f.coeff 2) hmod
  have hg : highPart n b₁ = highPart n b₂ := by
    have h1 : monicDeg n b₁ p₂ = monicDeg n b₂ p₂ := by rw [← hp] at hxy ⊢; exact hxy
    have h2 := congrArg (fun f : (ZMod 3)[X] => f - lowPart p₂) h1
    have h3 : monicDeg n b₁ p₂ - lowPart p₂ = highPart n b₁ := by
      rw [monicDeg_eq]
      exact add_sub_cancel_right (highPart n b₁) (lowPart p₂)
    have h4 : monicDeg n b₂ p₂ - lowPart p₂ = highPart n b₂ := by
      rw [monicDeg_eq]
      exact add_sub_cancel_right (highPart n b₂) (lowPart p₂)
    rw [← h3, ← h4]
    exact h2
  have hb : b₁ = b₂ := by
    unfold highPart at hg
    have h4 : modulus3 * (monicOf (n - 3) b₁ - monicOf (n - 3) b₂) = 0 := by
      rw [mul_sub, hg, sub_self]
    have h5 := (mul_eq_zero.mp h4).resolve_left monic_modulus3.ne_zero
    exact monicOf_injective (n - 3) (sub_eq_zero.mp h5)
  exact Prod.ext hb hp

/-- 每个 `n ≥ 3` 次首一多项式都落在参数化中：带余除以 `M`。 -/
theorem monicDeg_surjective (n : ℕ) (hn : 3 ≤ n) :
    ∀ f : (ZMod 3)[X], Monic f → f.natDegree = n →
      ∃ x : (Fin (n - 3) → ZMod 3) × (Fin 3 → ZMod 3), f = monicDeg n x.1 x.2 := by
  intro f hf hdeg
  set g := f /ₘ modulus3 with hg_def
  set r := f %ₘ modulus3 with hr_def
  have hgn : g.natDegree = n - 3 := by
    have h := natDegree_divByMonic f monic_modulus3
    rw [hdeg, natDegree_modulus3] at h
    rw [hg_def]
    exact h
  have hgm : Monic g := by
    rw [hg_def, Polynomial.Monic]
    rw [leadingCoeff_divByMonic_of_monic monic_modulus3]
    · exact hf
    · rw [degree_eq_natDegree monic_modulus3.ne_zero, degree_eq_natDegree hf.ne_zero]
      rw [natDegree_modulus3, hdeg]
      exact_mod_cast hn
  have hrd : r.natDegree ≤ 2 := by
    rw [hr_def]
    have h1 := degree_modByMonic_lt f monic_modulus3
    rw [degree_eq_natDegree monic_modulus3.ne_zero, natDegree_modulus3] at h1
    by_cases h2 : f %ₘ modulus3 = 0
    · rw [h2]
      simp
    · rw [degree_eq_natDegree h2] at h1
      norm_cast at h1
      omega
  have hg_eq : g = monicOf (n - 3) (fun i => g.coeff i) := eq_monicOf g (n - 3) hgm hgn
  have hr_eq : r = lowPart (fun j => r.coeff j) := by
    unfold lowPart
    ext k
    rcases Nat.lt_or_ge k 3 with hk | hk
    · rw [coeff_add, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
      rcases k with (_ | _ | _ | k)
      · simp
      · simp
      · simp
      · exfalso
        omega
    · have h1 : r.coeff k = 0 :=
          coeff_eq_zero_of_natDegree_lt (by omega : k > r.natDegree)
      rw [h1, coeff_add, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
      simp only [if_neg (by omega : ¬(k = 0)), if_neg (by omega : ¬(k = 1)),
        if_neg (by omega : ¬(k = 2))]
      simp
  refine ⟨(fun i => g.coeff i, fun j => r.coeff j), ?_⟩
  calc f = r + modulus3 * g := by
        rw [hr_def, hg_def]
        exact (modByMonic_add_div f modulus3).symm
    _ = lowPart (fun j => r.coeff j) + modulus3 * monicOf (n - 3) (fun i => g.coeff i) := by
        rw [← hr_eq, ← hg_eq]
    _ = monicDeg n (fun i => g.coeff i) (fun j => r.coeff j) := by
        unfold monicDeg highPart
        rw [add_comm]

end FormalDerivativeRiemann
