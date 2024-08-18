import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

import FormalDerivativeRiemann.F3Quadratic
import FormalDerivativeRiemann.F3LFunction

/-!
# 任意首一三次模的整体抵消

本文件把 `F3LFunction` 中针对 `T³ - T` 的参数化与抵消推广到任意首一三次模 `M`。

* `monicDegM M n b p = M · g + r`：`g` 首一 `n - 3` 次，`deg r < 3`。
* `monicDegM_injective`、`monicDegM_surjective`：该参数化恰好取遍全体 `n ≥ 3` 次
  首一多项式。
* `chiOfM M χA f = χA (f %ₘ M 的系数向量)`：特征只依赖余式。
* `sum_chi_monicDegM`：若余类上特征和为零，则每一阶 `n ≥ 3` 的特征和为零，
  即 `L(u)` 至多二次。

`F3Family` 用三个具体的 `M`（分裂、一次乘二次、不可约三次）实例化本文件，
覆盖 `𝔽₃` 上全部三次 étale 代数的类型。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial

/-! ## 参数化 -/

/-- 高阶部分：`M · g`，`g` 为首一 `n - 3` 次多项式。 -/
noncomputable def highPartM (M : (ZMod 3)[X]) (n : ℕ)
    (b : Fin (n - 3) → ZMod 3) : (ZMod 3)[X] :=
  M * monicOf (n - 3) b

/-- 任意首一三次模下的参数化：`M · g + r`。 -/
noncomputable def monicDegM (M : (ZMod 3)[X]) (n : ℕ)
    (b : Fin (n - 3) → ZMod 3) (p : Fin 3 → ZMod 3) : (ZMod 3)[X] :=
  highPartM M n b + lowPart p

/-- `lowPart p` 在 `i : Fin 3` 处的系数就是 `p i`。 -/
theorem coeff_lowPart (p : Fin 3 → ZMod 3) (i : Fin 3) :
    (lowPart p).coeff (i : ℕ) = p i := by
  fin_cases i <;> simp [lowPart]

/-- `n ≥ 3` 时 `M · g` 的次数为 `n`。 -/
theorem natDegree_highPartM {M : (ZMod 3)[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (n : ℕ) (hn : 3 ≤ n) (b : Fin (n - 3) → ZMod 3) :
    (highPartM M n b).natDegree = n := by
  unfold highPartM
  rw [Monic.natDegree_mul hM (monic_monicOf (n - 3) b), hdeg, natDegree_monicOf]
  omega

/-- `M · g` 首一。 -/
theorem monic_highPartM {M : (ZMod 3)[X]} (hM : Monic M) (n : ℕ)
    (b : Fin (n - 3) → ZMod 3) : Monic (highPartM M n b) :=
  Monic.mul hM (monic_monicOf (n - 3) b)

/-- `n ≥ 3` 时参数化多项式的次数为 `n`。 -/
theorem natDegree_monicDegM {M : (ZMod 3)[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (n : ℕ) (hn : 3 ≤ n) (b : Fin (n - 3) → ZMod 3) (p : Fin 3 → ZMod 3) :
    (monicDegM M n b p).natDegree = n := by
  unfold monicDegM
  have hlt : (lowPart p).natDegree < (highPartM M n b).natDegree := by
    rw [natDegree_highPartM hM hdeg n hn b]
    have := natDegree_lowPart_le p
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_highPartM hM hdeg n hn b]

/-- `n ≥ 3` 时参数化多项式首一。 -/
theorem monic_monicDegM {M : (ZMod 3)[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (n : ℕ) (hn : 3 ≤ n) (b : Fin (n - 3) → ZMod 3) (p : Fin 3 → ZMod 3) :
    Monic (monicDegM M n b p) := by
  show (monicDegM M n b p).coeff (monicDegM M n b p).natDegree = 1
  rw [natDegree_monicDegM hM hdeg n hn b p]
  unfold monicDegM
  rw [coeff_add]
  have hlow : (lowPart p).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (by
      have h := natDegree_lowPart_le p
      omega)
  have hhigh : (highPartM M n b).coeff n = 1 := by
    have hnd := natDegree_highPartM hM hdeg n hn b
    have h2 := coeff_natDegree (p := highPartM M n b)
    rw [hnd] at h2
    rw [h2]
    exact monic_highPartM hM n b
  rw [hlow, hhigh]
  simp

/-- 模 `M` 的余式与 `lowPart` 一致。 -/
theorem modByMonic_monicDegM {M : (ZMod 3)[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (n : ℕ) (b : Fin (n - 3) → ZMod 3) (p : Fin 3 → ZMod 3) :
    (monicDegM M n b p) %ₘ M = lowPart p := by
  unfold monicDegM
  refine (div_modByMonic_unique (monicOf (n - 3) b) (lowPart p) hM
    ⟨add_comm _ _, ?_⟩).2
  calc degree (lowPart p) ≤ (lowPart p).natDegree := degree_le_natDegree
    _ < 3 := by
        have hlt : (lowPart p).natDegree < 3 := by
          have := natDegree_lowPart_le p
          omega
        exact_mod_cast hlt
    _ = degree M := by
        rw [degree_eq_natDegree hM.ne_zero, hdeg]
        rfl

/-- 参数化是单射。 -/
theorem monicDegM_injective {M : (ZMod 3)[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (n : ℕ) (hn : 3 ≤ n) :
    Function.Injective
      (fun x : (Fin (n - 3) → ZMod 3) × (Fin 3 → ZMod 3) =>
        monicDegM M n x.1 x.2) := by
  intro ⟨b₁, p₁⟩ ⟨b₂, p₂⟩ hxy
  have hmod : lowPart p₁ = lowPart p₂ := by
    have h1 := congrArg (fun f : (ZMod 3)[X] => f %ₘ M) hxy
    rw [modByMonic_monicDegM hM hdeg, modByMonic_monicDegM hM hdeg] at h1
    exact h1
  have hp : p₁ = p₂ := by
    refine funext fun i => ?_
    fin_cases i
    · simpa [lowPart] using congrArg (fun f : (ZMod 3)[X] => f.coeff 0) hmod
    · simpa [lowPart] using congrArg (fun f : (ZMod 3)[X] => f.coeff 1) hmod
    · simpa [lowPart] using congrArg (fun f : (ZMod 3)[X] => f.coeff 2) hmod
  have hg : highPartM M n b₁ = highPartM M n b₂ := by
    have h1 : monicDegM M n b₁ p₂ = monicDegM M n b₂ p₂ := by rw [← hp] at hxy ⊢; exact hxy
    have h2 := congrArg (fun f : (ZMod 3)[X] => f - lowPart p₂) h1
    have h3 : monicDegM M n b₁ p₂ - lowPart p₂ = highPartM M n b₁ := by
      unfold monicDegM
      exact add_sub_cancel_right (highPartM M n b₁) (lowPart p₂)
    have h4 : monicDegM M n b₂ p₂ - lowPart p₂ = highPartM M n b₂ := by
      unfold monicDegM
      exact add_sub_cancel_right (highPartM M n b₂) (lowPart p₂)
    rw [← h3, ← h4]
    exact h2
  have hb : b₁ = b₂ := by
    unfold highPartM at hg
    have h4 : M * (monicOf (n - 3) b₁ - monicOf (n - 3) b₂) = 0 := by
      rw [mul_sub, hg, sub_self]
    have h5 := (mul_eq_zero.mp h4).resolve_left hM.ne_zero
    exact monicOf_injective (n - 3) (sub_eq_zero.mp h5)
  exact Prod.ext hb hp

/-- 每个 `n ≥ 3` 次首一多项式都落在参数化中。 -/
theorem monicDegM_surjective {M : (ZMod 3)[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (n : ℕ) (hn : 3 ≤ n) :
    ∀ f : (ZMod 3)[X], Monic f → f.natDegree = n →
      ∃ x : (Fin (n - 3) → ZMod 3) × (Fin 3 → ZMod 3), f = monicDegM M n x.1 x.2 := by
  intro f hf hfdeg
  set g := f /ₘ M with hg_def
  set r := f %ₘ M with hr_def
  have hgn : g.natDegree = n - 3 := by
    have h := natDegree_divByMonic f hM
    rw [hfdeg, hdeg] at h
    rw [hg_def]
    exact h
  have hgm : Monic g := by
    rw [hg_def, Polynomial.Monic]
    rw [leadingCoeff_divByMonic_of_monic hM]
    · exact hf
    · rw [degree_eq_natDegree hM.ne_zero, degree_eq_natDegree hf.ne_zero]
      rw [hdeg, hfdeg]
      exact_mod_cast hn
  have hrd : r.natDegree ≤ 2 := by
    rw [hr_def]
    have h1 := degree_modByMonic_lt f hM
    rw [degree_eq_natDegree hM.ne_zero, hdeg] at h1
    by_cases h2 : f %ₘ M = 0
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
  calc f = r + M * g := by
        rw [hr_def, hg_def]
        exact (modByMonic_add_div f M).symm
    _ = lowPart (fun j => r.coeff j) + M * monicOf (n - 3) (fun i => g.coeff i) := by
        rw [← hr_eq, ← hg_eq]
    _ = monicDegM M n (fun i => g.coeff i) (fun j => r.coeff j) := by
        unfold monicDegM highPartM
        rw [add_comm]

/-! ## 特征只依赖余式与整体抵消 -/

/-- 由余类特征 `χA` 诱导的多项式特征：只读 `f %ₘ M` 的系数。 -/
noncomputable def chiOfM (M : (ZMod 3)[X]) (χA : (Fin 3 → ZMod 3) → ℂ) :
    (ZMod 3)[X] → ℂ :=
  fun f => χA (fun i => (f %ₘ M).coeff i)

/-- 参数化多项式上的特征等于余类的特征。 -/
theorem chiOfM_monicDegM {M : (ZMod 3)[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (χA : (Fin 3 → ZMod 3) → ℂ) (n : ℕ) (hn : 3 ≤ n)
    (b : Fin (n - 3) → ZMod 3) (p : Fin 3 → ZMod 3) :
    chiOfM M χA (monicDegM M n b p) = χA p := by
  unfold chiOfM
  have hfun : (fun i : Fin 3 => (monicDegM M n b p %ₘ M).coeff i) = p := by
    funext i
    rw [modByMonic_monicDegM hM hdeg, coeff_lowPart]
  rw [hfun]

/-- 余类上特征和为零，则每阶 `n ≥ 3` 的首一多项式上特征和为零。 -/
theorem sum_chi_monicDegM {M : (ZMod 3)[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (χA : (Fin 3 → ZMod 3) → ℂ)
    (hS : ∑ p : Fin 3 → ZMod 3, χA p = 0) (n : ℕ) (hn : 3 ≤ n) :
    ∑ x : (Fin (n - 3) → ZMod 3) × (Fin 3 → ZMod 3),
      chiOfM M χA (monicDegM M n x.1 x.2) = 0 := by
  classical
  rw [Fintype.sum_prod_type]
  have h : ∀ b : Fin (n - 3) → ZMod 3,
      (∑ p : Fin 3 → ZMod 3, chiOfM M χA (monicDegM M n b p)) = 0 := by
    intro b
    rw [Finset.sum_congr rfl (fun p _ => chiOfM_monicDegM hM hdeg χA n hn b p)]
    exact hS
  exact Finset.sum_eq_zero (fun b _ => h b)

end FormalDerivativeRiemann
