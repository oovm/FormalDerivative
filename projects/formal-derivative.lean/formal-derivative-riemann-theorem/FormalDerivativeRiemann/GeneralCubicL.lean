import FormalDerivativeRiemann.OddCharA1
import FormalDerivativeRiemann.OddCharRecurrence
import FormalDerivativeRiemann.CubicModulusGeneral
import FormalDerivativeRiemann.QuadraticFamily
import FormalDerivativeRiemann.FunctionFieldPowerSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 一般分裂三次模的 L 多项式闭合

固定奇特征有限域 `k` 与三个互异点 `a, b, c ∈ k`，模 `M = (X-a)(X-b)(X-c)`，
三点特征

`χ(P) = η(-1)^{deg P} η(P(a)) η(P(b)) η(P(c))`。

本文件证明：L 函数 `L(u) = Σ_n A_n u^n`（`A_n = Σ_{deg P = n, P 首一} χ(P)`）满足

`L(u) = 1 + S_f u + q u²`，其中 `S_f = Σ_x η((x-a)(x-b)(x-c))`，`q = #k`。

三个台阶：

* `AQabc_eq_zero`：`A_n = 0`（`n ≥ 3`）。余类 `deg < 3` 的取值映射
  `p ↦ (p(a),p(b),p(c))` 是 `k³` 上的双射（Vandermonde），故余类特征和为
  `(Σ η)³ = 0`；
* `AQabc_one`：`A_1 = S_f`。一次多项式的三点取值符号恰好抵消；
* `AQabc_two`：`A_2 = q`。把首一二次式按 `(P(a), P(b))` 重排后，对第三个值
  用 Jacobi 和恒等式 `Σ_v η(v)η(v+d) ∈ {-1, q-1}`，剩余因子的乘积恒为 1。

与指定曲线 `M = X(X-1)(X-2)`（`OddCharClosed`）的差别只在模的选取；这里的
`a,b,c` 任意互异。尖锐尺寸输入 `|S_f| ≤ 2√q` 仍不在本文件内：本文件只做
结构识别（L 多项式闭合），把尺寸留给整塔 Stepanov/Bombieri 型论证。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial MulChar
open scoped BigOperators

section GeneralCubic

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-! ## 三点特征 -/

/-- 三个互异点 `a,b,c` 上的三次模特征（整数值）。 -/
noncomputable def chiQabc (a b c : k) (P : k[X]) : ℤ :=
  quadraticChar k (-1) ^ P.natDegree *
    (quadraticChar k (P.eval a) * quadraticChar k (P.eval b)
      * quadraticChar k (P.eval c))

/-- 复值版本。 -/
noncomputable def chiQCabc (a b c : k) (P : k[X]) : ℂ :=
  (chiQabc a b c P : ℂ)

theorem chiQabc_one (a b c : k) : chiQabc a b c (1 : k[X]) = 1 := by
  unfold chiQabc
  simp

theorem chiQabc_mul (a b c : k) (P Q : k[X]) :
    chiQabc a b c (P * Q) = chiQabc a b c P * chiQabc a b c Q := by
  classical
  by_cases hP : P = 0
  · subst hP
    simp [chiQabc]
  by_cases hQ : Q = 0
  · subst hQ
    simp [chiQabc]
  unfold chiQabc
  rw [natDegree_mul hP hQ, eval_mul, eval_mul, eval_mul, map_mul, map_mul, map_mul, pow_add]
  ring

theorem chiQCabc_one (a b c : k) : chiQCabc a b c (1 : k[X]) = 1 := by
  unfold chiQCabc
  rw [chiQabc_one]
  norm_num

theorem chiQCabc_mul (a b c : k) (P Q : k[X]) :
    chiQCabc a b c (P * Q) = chiQCabc a b c P * chiQCabc a b c Q := by
  unfold chiQCabc
  rw [chiQabc_mul]
  push_cast
  ring

/-! ## 三次模 -/

/-- 三次模 `M = (X-a)(X-b)(X-c)`。 -/
noncomputable def Mabc (a b c : k) : k[X] := (X - C a) * (X - C b) * (X - C c)

theorem monic_Mabc (a b c : k) : (Mabc a b c).Monic :=
  ((monic_X_sub_C a).mul (monic_X_sub_C b)).mul (monic_X_sub_C c)

theorem natDegree_Mabc (a b c : k) : (Mabc a b c).natDegree = 3 := by
  unfold Mabc
  rw [Monic.natDegree_mul ((monic_X_sub_C a).mul (monic_X_sub_C b)) (monic_X_sub_C c),
    Monic.natDegree_mul (monic_X_sub_C a) (monic_X_sub_C b),
    natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]

theorem eval_Mabc_a (a b c : k) : (Mabc a b c).eval a = 0 := by
  unfold Mabc
  simp

theorem eval_Mabc_b (a b c : k) : (Mabc a b c).eval b = 0 := by
  unfold Mabc
  simp

theorem eval_Mabc_c (a b c : k) : (Mabc a b c).eval c = 0 := by
  unfold Mabc
  simp

/-! ## 低阶部分的三点取值与双射 -/

/-- 低阶部分在任意点的取值。 -/
theorem eval_lowPartG_gen (p : Fin 3 → k) (t : k) :
    (lowPartG p).eval t = p 0 + p 1 * t + p 2 * t ^ 2 := by
  unfold lowPartG
  simp

/-- 余类系数到三点取值的线性映射。 -/
noncomputable def eval3LM (a b c : k) : (Fin 3 → k) →ₗ[k] (k × k × k) where
  toFun p := ((lowPartG p).eval a, (lowPartG p).eval b, (lowPartG p).eval c)
  map_add' p q := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, eval_lowPartG_gen] <;> ring
  map_smul' r p := by
    ext <;> simp only [Pi.smul_apply, smul_eq_mul, eval_lowPartG_gen, Prod.smul_mk,
      RingHom.id_apply] <;> ring

/-- 三点取值全为零的二次以下多项式系数必为零。 -/
theorem eval3LM_eq_zero {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {p : Fin 3 → k} (hp : eval3LM a b c p = 0) : p = 0 := by
  have h1 : p 0 + p 1 * a + p 2 * a ^ 2 = 0 := by
    have h := congrArg Prod.fst hp
    change (lowPartG p).eval a = 0 at h
    simpa [eval_lowPartG_gen] using h
  have h2 : p 0 + p 1 * b + p 2 * b ^ 2 = 0 := by
    have h := congrArg (fun q : k × k × k => q.2.1) hp
    change (lowPartG p).eval b = 0 at h
    simpa [eval_lowPartG_gen] using h
  have h3 : p 0 + p 1 * c + p 2 * c ^ 2 = 0 := by
    have h := congrArg (fun q : k × k × k => q.2.2) hp
    change (lowPartG p).eval c = 0 at h
    simpa [eval_lowPartG_gen] using h
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hca : c - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hac)
  have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have e1 : p 1 * (b - a) + p 2 * (b ^ 2 - a ^ 2) = 0 := by
    linear_combination h2 - h1
  have e2 : p 1 * (c - a) + p 2 * (c ^ 2 - a ^ 2) = 0 := by
    linear_combination h3 - h1
  have f1 : p 1 + p 2 * (a + b) = 0 := by
    have hfac : (b - a) * (p 1 + p 2 * (a + b)) = 0 := by
      linear_combination e1
    exact (mul_eq_zero.mp hfac).resolve_left hba
  have f2 : p 1 + p 2 * (a + c) = 0 := by
    have hfac : (c - a) * (p 1 + p 2 * (a + c)) = 0 := by
      linear_combination e2
    exact (mul_eq_zero.mp hfac).resolve_left hca
  have hp2 : p 2 = 0 := by
    have h : p 2 * (b - c) = 0 := by
      linear_combination f1 - f2
    exact (mul_eq_zero.mp h).resolve_right hbc'
  have hp1 : p 1 = 0 := by
    have h := f1
    rw [hp2] at h
    simpa using h
  have hp0 : p 0 = 0 := by
    have h := h1
    rw [hp1, hp2] at h
    simpa using h
  funext i
  fin_cases i
  · simpa using hp0
  · simpa using hp1
  · simpa using hp2

/-- 三点取值映射是单射。 -/
theorem eval3LM_injective (a b c : k) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (eval3LM a b c) := by
  intro p q hpq
  have hzero : eval3LM a b c (p - q) = 0 := by
    rw [map_sub, hpq, sub_self]
  have hpq0 := eval3LM_eq_zero hab hac hbc hzero
  exact sub_eq_zero.mp hpq0

/-- 余类系数与三点取值的等价。 -/
noncomputable def eval3Equiv (a b c : k) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fin 3 → k) ≃ (k × k × k) :=
  Equiv.ofBijective (eval3LM a b c) (by
    have hcard : Fintype.card (Fin 3 → k) = Fintype.card (k × k × k) := by
      simp [Fintype.card_prod]
      ring
    exact (Fintype.bijective_iff_injective_and_card (eval3LM a b c)).mpr
      ⟨eval3LM_injective a b c hab hac hbc, hcard⟩)

@[simp]
theorem eval3Equiv_apply (a b c : k) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p : Fin 3 → k) :
    eval3Equiv a b c hab hac hbc p = eval3LM a b c p := rfl

/-- 三点特征在全部余类上的和为零（Vandermonde 换元 + `Σ η = 0`）。 -/
theorem sum_eta_eval3 (a b c : k) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) :
    (∑ p : Fin 3 → k, etaC k ((lowPartG p).eval a) * etaC k ((lowPartG p).eval b)
      * etaC k ((lowPartG p).eval c)) = 0 := by
  classical
  have hsum0 : (∑ x : k, etaC k x) = 0 := by
    have h := quadraticChar_sum_zero (F := k) hk
    have h' : ((∑ v : k, quadraticChar k v : ℤ) : ℂ) = 0 := by rw [h]; norm_num
    rwa [Int.cast_sum] at h'
  have hpair : ∀ x y : k, (∑ z : k, etaC k x * etaC k y * etaC k z) = 0 := by
    intro x y
    rw [← Finset.mul_sum, hsum0, mul_zero]
  have htriple : (∑ q : k × k × k, etaC k q.1 * etaC k q.2.1 * etaC k q.2.2) = 0 := by
    rw [Fintype.sum_prod_type]
    have h2 : ∀ x : k, (∑ q : k × k, etaC k x * etaC k q.1 * etaC k q.2) = 0 := by
      intro x
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero (fun y _ => hpair x y)
    exact Finset.sum_eq_zero (fun x _ => h2 x)
  rw [Fintype.sum_equiv (eval3Equiv a b c hab hac hbc)
    (fun p : Fin 3 → k => etaC k ((lowPartG p).eval a) * etaC k ((lowPartG p).eval b)
      * etaC k ((lowPartG p).eval c))
    (fun q : k × k × k => etaC k q.1 * etaC k q.2.1 * etaC k q.2.2)
    (fun p => by
      rw [eval3Equiv_apply]
      rfl)]
  exact htriple

/-! ## 高阶系数归零 -/

/-- `monicDegMG` 的三点特征只依赖低阶余类部分。 -/
theorem chiQCabc_monicDegMG {a b c : k} (hM : (Mabc a b c).Monic)
    (hdeg : (Mabc a b c).natDegree = 3) (n : ℕ) (hn : 3 ≤ n)
    (v : Fin (n - 3) → k) (p : Fin 3 → k) :
    chiQCabc a b c (monicDegMG (Mabc a b c) n v p)
      = etaC k (-1) ^ n * (etaC k ((lowPartG p).eval a) * etaC k ((lowPartG p).eval b)
          * etaC k ((lowPartG p).eval c)) := by
  have heva : (monicDegMG (Mabc a b c) n v p).eval a = (lowPartG p).eval a := by
    unfold monicDegMG highPartMG
    rw [eval_add, eval_mul, eval_Mabc_a, zero_mul, zero_add]
  have hevb : (monicDegMG (Mabc a b c) n v p).eval b = (lowPartG p).eval b := by
    unfold monicDegMG highPartMG
    rw [eval_add, eval_mul, eval_Mabc_b, zero_mul, zero_add]
  have hevc : (monicDegMG (Mabc a b c) n v p).eval c = (lowPartG p).eval c := by
    unfold monicDegMG highPartMG
    rw [eval_add, eval_mul, eval_Mabc_c, zero_mul, zero_add]
  unfold chiQCabc chiQabc
  rw [natDegree_monicDegMG hM hdeg n hn v p, heva, hevb, hevc]
  push_cast
  simp only [etaC_apply]

/-- **`A_n = 0`**（`n ≥ 3`）对一般分裂三次模成立。 -/
theorem AQabc_eq_zero {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) (n : ℕ) (hn : 3 ≤ n) :
    AQ (chiQCabc a b c) n = 0 := by
  classical
  have hM : (Mabc a b c).Monic := monic_Mabc a b c
  have hdeg : (Mabc a b c).natDegree = 3 := natDegree_Mabc a b c
  rw [AQ, monicFinsetQ, Finset.sum_image (fun x _ y _ h => monicOfG_injective n h),
    sum_monicOfG_eq_sum_monicDegG hM hdeg n hn]
  rw [Finset.sum_congr rfl (fun x _ => chiQCabc_monicDegMG hM hdeg n hn x.1 x.2),
    Fintype.sum_prod_type]
  refine Finset.sum_eq_zero (fun v _ => ?_)
  rw [← Finset.mul_sum, sum_eta_eval3 a b c hab hac hbc hk, mul_zero]

/-- `A_0 = 1`（任意点集，只要 `χ(1) = 1`）。 -/
theorem AQabc_zero (a b c : k) : AQ (chiQCabc a b c) 0 = 1 := by
  classical
  rw [AQ]
  have h : monicFinsetQ (k := k) 0 = {1} := by
    ext f
    rw [mem_monicFinsetQ, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hd⟩
      exact monic_eq_one_of_natDegree_zero_k hm hd
    · rintro rfl
      exact ⟨monic_one, natDegree_one⟩
  rw [h, Finset.sum_singleton, chiQCabc_one]

/-! ## 一次系数 -/

/-- 一般三次模对应的曲线点数误差 `S_f = Σ_x η((x-a)(x-b)(x-c))`。 -/
noncomputable def Sf (a b c : k) : ℤ :=
  ∑ x : k, quadraticChar k ((x - a) * (x - b) * (x - c))

/-- **`A_1 = S_f`**。 -/
theorem AQabc_one (a b c : k) : AQ (chiQCabc a b c) 1 = (Sf a b c : ℂ) := by
  classical
  have hexp : AQ (chiQCabc a b c) 1
      = ∑ t : k, etaC k (-1)
          * (etaC k (a + t) * etaC k (b + t) * etaC k (c + t)) := by
    rw [AQ, monicFinsetQ, Finset.sum_image (fun x _ y _ h => monicOfG_injective 1 h)]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) k)
      (fun x : Fin 1 → k => chiQCabc a b c (monicOfG 1 x))
      (fun t : k => chiQCabc a b c (monicOfG 1 (fun _ => t))) ?_]
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      unfold chiQCabc chiQabc
      rw [natDegree_monicOfG, pow_one, eval_monicOfG_one, eval_monicOfG_one,
        eval_monicOfG_one]
      push_cast
      simp only [etaC_apply]
    · intro x
      have h : x = fun _ => x 0 := by funext i; fin_cases i; rfl
      rw [h]
      simp
  have hterm : ∀ t : k,
      etaC k (-1) * (etaC k (a + t) * etaC k (b + t) * etaC k (c + t))
        = etaC k (((-t) - a) * ((-t) - b) * ((-t) - c)) := by
    intro t
    have hneg : ∀ x : k, etaC k (x + t) = etaC k (-1) * etaC k ((-t) - x) := by
      intro x
      rw [show x + t = (-1) * ((-t) - x) by ring, map_mul]
    rw [hneg a, hneg b, hneg c]
    have hsq : etaC k (-1) * etaC k (-1) = 1 := etaC_sq_eq_one (-1) (by norm_num)
    have hprod : etaC k (((-t) - a) * ((-t) - b) * ((-t) - c))
        = etaC k ((-t) - a) * etaC k ((-t) - b) * etaC k ((-t) - c) := by
      rw [map_mul, map_mul]
    rw [hprod]
    calc etaC k (-1) * ((etaC k (-1) * etaC k ((-t) - a)) * (etaC k (-1) * etaC k ((-t) - b))
          * (etaC k (-1) * etaC k ((-t) - c)))
        = (etaC k (-1) * etaC k (-1)) * (etaC k (-1) * etaC k (-1))
            * (etaC k ((-t) - a) * etaC k ((-t) - b) * etaC k ((-t) - c)) := by ring
      _ = etaC k ((-t) - a) * etaC k ((-t) - b) * etaC k ((-t) - c) := by
          rw [hsq]; ring
  rw [hexp, Finset.sum_congr rfl (fun t _ => hterm t)]
  rw [Fintype.sum_equiv (Equiv.neg k)
    (fun t : k => etaC k (((-t) - a) * ((-t) - b) * ((-t) - c)))
    (fun x : k => etaC k ((x - a) * (x - b) * (x - c))) (fun t => by
      show etaC k (((-t) - a) * ((-t) - b) * ((-t) - c))
        = etaC k (((-t) - a) * ((-t) - b) * ((-t) - c))
      rfl)]
  have h : ((∑ x : k, quadraticChar k ((x - a) * (x - b) * (x - c)) : ℤ) : ℂ)
      = ((Sf a b c : ℤ) : ℂ) := by rfl
  rwa [Int.cast_sum] at h

/-! ## 二次系数 -/

/-- 平移特征和为零。 -/
theorem sum_etaC_eq_zero (hk : ringChar k ≠ 2) : (∑ x : k, etaC k x) = 0 := by
  have h := quadraticChar_sum_zero (F := k) hk
  have h' : ((∑ v : k, quadraticChar k v : ℤ) : ℂ) = 0 := by rw [h]; norm_num
  rwa [Int.cast_sum] at h'

/-- `Σ_v η(v)η(v+d)`：`d = 0` 时为 `q-1`，否则为 `-1`（Jacobi 和的平移版）。 -/
theorem sum_etaC_mul_etaC_add (hk : ringChar k ≠ 2) (d : k) :
    (∑ v : k, etaC k v * etaC k (v + d))
      = if d = 0 then (Fintype.card k - 1 : ℂ) else -1 := by
  classical
  by_cases hd : d = 0
  · subst hd
    simp only [add_zero, if_pos rfl]
    exact sum_etaC_sq
  · rw [if_neg hd]
    have hterm : ∀ v : k, etaC k v * etaC k (v + d)
        = etaC k (-1) * (etaC k (-v) * etaC k (d - (-v))) := by
      intro v
      have h1 : etaC k (-v) = etaC k (-1) * etaC k v := by
        rw [show -v = (-1) * v by ring, map_mul]
      have h2 : d - (-v) = v + d := by ring
      rw [h1, h2]
      have hsq : etaC k (-1) * etaC k (-1) = 1 := etaC_sq_eq_one (-1) (by norm_num)
      calc etaC k v * etaC k (v + d)
          = (etaC k (-1) * etaC k (-1)) * (etaC k v * etaC k (v + d)) := by
              rw [hsq, one_mul]
        _ = etaC k (-1) * ((etaC k (-1) * etaC k v) * etaC k (v + d)) := by ring
    rw [Finset.sum_congr rfl (fun v _ => hterm v), ← Finset.mul_sum]
    have hcomp : (∑ v : k, etaC k (-v) * etaC k (d - (-v)))
        = ∑ w : k, etaC k w * etaC k (d - w) :=
      Equiv.sum_comp (Equiv.neg k) (fun w : k => etaC k w * etaC k (d - w))
    rw [hcomp, sum_etaC_mul_etaC_sub_ne_zero hk hd]
    have hsq : etaC k (-1) * etaC k (-1) = 1 := etaC_sq_eq_one (-1) (by norm_num)
    rw [mul_neg, hsq]

/-- 二次式取值映射 `(p₁,p₂) ↦ (P(a),P(b))` 的显式等价。 -/
noncomputable def quadEvalEquiv (a b : k) (hab : a ≠ b) : (k × k) ≃ (k × k) where
  toFun p := (a ^ 2 + p.1 + p.2 * a, b ^ 2 + p.1 + p.2 * b)
  invFun q := (q.1 - a ^ 2 - (((q.1 - q.2) / (a - b)) - (a + b)) * a,
    (q.1 - q.2) / (a - b) - (a + b))
  left_inv p := by
    obtain ⟨p1, p2⟩ := p
    have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
    ext <;> simp <;> field_simp [hd] <;> ring
  right_inv q := by
    obtain ⟨q1, q2⟩ := q
    have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
    ext <;> simp <;> field_simp [hd] <;> ring

/-- 二次式在第三点的取值写成前两点取值的一次式。 -/
theorem eval_quad_third {a b c p1 p2 : k} (hab : a ≠ b) :
    c ^ 2 + p1 + p2 * c
      = (c - a) * (c - b)
        + ((b - c) / (b - a)) * (a ^ 2 + p1 + p2 * a)
        + ((c - a) / (b - a)) * (b ^ 2 + p1 + p2 * b) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp [hba]
  ring

/-- **`A_2 = q`**（任意互异三点）。 -/
theorem AQabc_two {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) :
    AQ (chiQCabc a b c) 2 = (Fintype.card k : ℂ) := by
  classical
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hca : c - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hac)
  have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
  set ν : k := (c - a) * (c - b) with hν
  set lam : k := (b - c) / (b - a) with hlamdef
  set μ : k := (c - a) / (b - a) with hμdef
  set u₀ : k := -ν / lam with hu₀def
  have hlam : lam ≠ 0 := by
    rw [hlamdef]
    exact div_ne_zero hbc' hba
  have hμ : μ ≠ 0 := by
    rw [hμdef]
    exact div_ne_zero hca hba
  -- 展开
  have hexp : AQ (chiQCabc a b c) 2
      = ∑ p : k × k,
          etaC k (a ^ 2 + p.1 + p.2 * a) * etaC k (b ^ 2 + p.1 + p.2 * b)
            * etaC k (c ^ 2 + p.1 + p.2 * c) := by
    rw [AQ, monicFinsetQ, Finset.sum_image (fun x _ y _ h => monicOfG_injective 2 h)]
    refine Fintype.sum_equiv (finTwoArrowEquiv k)
      (fun x : Fin 2 → k => chiQCabc a b c (monicOfG 2 x))
      (fun p : k × k =>
        etaC k (a ^ 2 + p.1 + p.2 * a) * etaC k (b ^ 2 + p.1 + p.2 * b)
          * etaC k (c ^ 2 + p.1 + p.2 * c)) ?_
    intro x
    unfold chiQCabc chiQabc
    rw [natDegree_monicOfG, eval_monicOfG_two, eval_monicOfG_two, eval_monicOfG_two]
    push_cast
    have hsq : ((quadraticChar k (-1) : ℤ) : ℂ) ^ 2 = 1 := by
      have h := etaC_sq_eq_one (-1) (by norm_num : (-1 : k) ≠ 0)
      simp only [etaC_apply] at h
      rw [pow_two]
      exact h
    rw [hsq, one_mul]
    simp only [etaC_apply]
    simp [finTwoArrowEquiv]
  -- 换元 `(p₁,p₂) ↦ (P(a),P(b))`
  have hchange : (∑ p : k × k,
        etaC k (a ^ 2 + p.1 + p.2 * a) * etaC k (b ^ 2 + p.1 + p.2 * b)
          * etaC k (c ^ 2 + p.1 + p.2 * c))
      = ∑ q : k × k, etaC k q.1 * etaC k q.2 * etaC k (ν + lam * q.1 + μ * q.2) := by
    refine Fintype.sum_equiv (quadEvalEquiv a b hab) _ _ ?_
    intro p
    have hthird : c ^ 2 + p.1 + p.2 * c
        = ν + lam * (a ^ 2 + p.1 + p.2 * a) + μ * (b ^ 2 + p.1 + p.2 * b) := by
      rw [hν, hlamdef, hμdef]
      exact eval_quad_third hab
    change etaC k (a ^ 2 + p.1 + p.2 * a) * etaC k (b ^ 2 + p.1 + p.2 * b)
        * etaC k (c ^ 2 + p.1 + p.2 * c)
      = etaC k (a ^ 2 + p.1 + p.2 * a) * etaC k (b ^ 2 + p.1 + p.2 * b)
        * etaC k (ν + lam * (a ^ 2 + p.1 + p.2 * a) + μ * (b ^ 2 + p.1 + p.2 * b))
    rw [hthird]
  -- 内层 Jacobi 平移和
  have hinner : ∀ u : k,
      (∑ v : k, etaC k u * etaC k v * etaC k (ν + lam * u + μ * v))
        = if u = u₀ then etaC k μ * etaC k u₀ * (Fintype.card k - 1 : ℂ)
          else -etaC k μ * etaC k u := by
    intro u
    have hw : ∀ v : k, ν + lam * u + μ * v = μ * (v + (lam * u + ν) / μ) := by
      intro v
      field_simp [hμ]
      ring
    calc (∑ v : k, etaC k u * etaC k v * etaC k (ν + lam * u + μ * v))
        = ∑ v : k, etaC k u * etaC k μ
            * (etaC k v * etaC k (v + (lam * u + ν) / μ)) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [hw v, map_mul]
          ring
      _ = etaC k u * etaC k μ
            * (∑ v : k, etaC k v * etaC k (v + (lam * u + ν) / μ)) := by
          rw [Finset.mul_sum]
      _ = etaC k u * etaC k μ
            * (if (lam * u + ν) / μ = 0 then (Fintype.card k - 1 : ℂ) else -1) := by
          rw [sum_etaC_mul_etaC_add hk]
      _ = if u = u₀ then etaC k μ * etaC k u₀ * (Fintype.card k - 1 : ℂ)
          else -etaC k μ * etaC k u := by
          by_cases hu : u = u₀
          · have hnum : lam * u₀ + ν = 0 := by
              rw [hu₀def]
              field_simp [hlam]
              ring
            have hd0 : (lam * u + ν) / μ = 0 := by
              rw [hu, hnum, zero_div]
            rw [if_pos hd0, if_pos hu, hu]
            ring
          · have hd0 : ¬ ((lam * u + ν) / μ = 0) := by
              intro h
              apply hu
              have hnum : lam * u + ν = 0 := (div_eq_zero_iff.mp h).resolve_right hμ
              rw [hu₀def]
              field_simp [hlam]
              linear_combination hnum
            rw [if_neg hd0, if_neg hu]
            ring
  -- 外层求和
  have hsum_u : (∑ u : k,
        (if u = u₀ then etaC k μ * etaC k u₀ * (Fintype.card k - 1 : ℂ)
          else -etaC k μ * etaC k u))
      = (Fintype.card k : ℂ) * (etaC k μ * etaC k u₀) := by
    have hsplit : ∀ u : k,
        (if u = u₀ then etaC k μ * etaC k u₀ * (Fintype.card k - 1 : ℂ)
          else -etaC k μ * etaC k u)
          = -etaC k μ * etaC k u
            + (if u = u₀ then etaC k μ * etaC k u₀ * (Fintype.card k : ℂ) else 0) := by
      intro u
      by_cases hu : u = u₀
      · subst hu
        rw [if_pos rfl, if_pos rfl]
        ring
      · rw [if_neg hu, if_neg hu]
        ring
    rw [Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib]
    have h1 : (∑ u : k, -etaC k μ * etaC k u) = 0 := by
      rw [← Finset.mul_sum, sum_etaC_eq_zero hk, mul_zero]
    have h2 : (∑ u : k,
        (if u = u₀ then etaC k μ * etaC k u₀ * (Fintype.card k : ℂ) else 0))
        = etaC k μ * etaC k u₀ * (Fintype.card k : ℂ) := by
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ u₀)]
    rw [h1, h2, zero_add, mul_comm]
  -- 最终常数
  have hkey : μ * u₀ = (c - a) ^ 2 := by
    rw [hμdef, hu₀def, hν, hlamdef]
    field_simp [hba, hbc', hca]
    ring
  have heta : etaC k μ * etaC k u₀ = 1 := by
    rw [← map_mul, hkey, pow_two, map_mul]
    exact etaC_sq_eq_one (c - a) (sub_ne_zero.mpr (Ne.symm hac))
  rw [hexp, hchange, Fintype.sum_prod_type,
    Finset.sum_congr rfl (fun u _ => hinner u), hsum_u, heta, mul_one]

/-! ## L 多项式闭合 -/

/-- 由三点特征定义的 L 函数。 -/
noncomputable def LQabc (a b c : k) (u : ℂ) : ℂ :=
  ∑' n : ℕ, AQ (chiQCabc a b c) n * u ^ n

/-- **L 多项式闭合**：`L(u) = 1 + S_f u + q u²`。 -/
theorem LQabc_eq_poly {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) (u : ℂ) :
    LQabc a b c u = 1 + (Sf a b c : ℂ) * u + (Fintype.card k : ℂ) * u ^ 2 := by
  unfold LQabc
  rw [tsum_eq_sum (s := Finset.range 3) (fun n hn => by
    have h3 : 3 ≤ n := by
      simpa only [Finset.mem_range, not_lt] using hn
    rw [AQabc_eq_zero hab hac hbc hk n h3, zero_mul])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, AQabc_zero, AQabc_one,
    AQabc_two hab hac hbc hk, pow_zero, pow_one, pow_two, one_mul, zero_add]

/-- 与整族二次约定对齐：`L(u) = familyL q (-S_f) u`。 -/
theorem LQabc_eq_familyL {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) (u : ℂ) :
    LQabc a b c u = familyL (Fintype.card k : ℝ) (-(Sf a b c : ℝ)) u := by
  rw [LQabc_eq_poly hab hac hbc hk u]
  unfold familyL
  push_cast
  ring

/-- 判别式界 `S_f² ≤ 4q` 时，L 的每个复零点满足 `‖u‖² = q⁻¹`。 -/
theorem LQabc_root_normSq {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) (hbound : (Sf a b c : ℝ) ^ 2 ≤ 4 * (Fintype.card k : ℝ))
    {u : ℂ} (hu : LQabc a b c u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hq : (0 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha : (-(Sf a b c : ℝ)) ^ 2 ≤ 4 * (Fintype.card k : ℝ) := by
    rw [neg_sq]
    exact hbound
  rw [LQabc_eq_familyL hab hac hbc hk u] at hu
  exact familyL_root_normSq hq ha hu

/-- 判别式界下 `u = q^{-s}` 零点的临界线。 -/
theorem LQabc_critical_line {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) (hbound : (Sf a b c : ℝ) ^ 2 ≤ 4 * (Fintype.card k : ℝ))
    {s : ℂ} (h : LQabc a b c ((Fintype.card k : ℂ) ^ (-s)) = 0) : s.re = 1 / 2 := by
  have hq : (1 : ℝ) < (Fintype.card k : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  have ha : (-(Sf a b c : ℝ)) ^ 2 ≤ 4 * (Fintype.card k : ℝ) := by
    rw [neg_sq]
    exact hbound
  have hpoly := LQabc_eq_familyL hab hac hbc hk ((Fintype.card k : ℂ) ^ (-s))
  rw [hpoly] at h
  exact familyL_critical_line hq ha h rfl

/-- **整塔幂和接口**：若两个逆根 `α,β` 满足 `αβ = q`、`α+β = -S_f`，且其幂和对某个
与 `r` 无关的 `C` 一致有界，则 L 的复零点满足 `‖u‖² = q⁻¹`。

这是把后续“整塔一致 Stepanov/Bombieri 界”接入本 L 多项式的官方入口：
`L(u) = 1 + S_f u + q u² = (1 - αu)(1 - βu)`，故 `α + β = -S_f`、`αβ = q`。 -/
theorem LQabc_root_normSq_of_uniform_powerSum {a b c : k} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hk : ringChar k ≠ 2) {C : ℝ} (hC : 0 ≤ C) {α β : ℂ}
    (hαβ : α * β = (Fintype.card k : ℂ)) (hsum : α + β = -(Sf a b c : ℂ))
    (hbound : ∀ r : ℕ, 1 ≤ r →
      ‖α ^ r + β ^ r‖ ≤ C * (Real.sqrt (Fintype.card k : ℝ)) ^ r)
    {u : ℂ} (hu : LQabc a b c u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hq : (0 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum' : α + β = ((-(Sf a b c : ℝ)) : ℂ) := by
    rw [hsum]
    push_cast
    ring
  rw [LQabc_eq_familyL hab hac hbc hk u] at hu
  exact familyL_root_normSq_of_uniform_powerSum hq hC hαβ hsum' hbound u hu

end GeneralCubic

end FormalDerivativeRiemann
