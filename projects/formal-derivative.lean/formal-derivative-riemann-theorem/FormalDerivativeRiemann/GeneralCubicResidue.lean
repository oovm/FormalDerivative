import FormalDerivativeRiemann.GeneralCubicChar
import FormalDerivativeRiemann.OddCharEuler
import FormalDerivativeRiemann.CubicModulusGeneral
import Mathlib.RingTheory.Polynomial.Resultant.Basic

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 任意首一三次模的余类零化：`A_n = 0`（`n ≥ 3`）

`GeneralCubicL` 用三点 Vandermonde 处理分裂三次模 `(X-a)(X-b)(X-c)`。本文件
给出对**任意**首一三次模 `f`（分裂、混合、不可约）都成立的统一论证：

* `resultant_eq_sign_mul_resultant_mod`：对首一 `P`（`deg P ≥ 3`），
  `Res(P,f) = (-1)^{deg P} · Res(f, P %ₘ f)`；
* `chiResC_eq_sign_mul_eta_resultant_mod`：
  `χ_f(P) = η(-1)^{deg P} · η(Res(f, P %ₘ f))`；
* `sum_etaC_resultant_lowPart`：低阶余类上的特征和
  `Σ_{deg r<3} η(Res(f,r)) = 0`。证明用二次特征取到 `-1` 的元素 `λ` 作伸缩
  `r ↦ λr`：`Res(f,λr)=λ³Res(f,r)`，故 `η(λ)=-1` 时总和 `S` 满足 `S=-S`；
* `AQ_zero_of_cubic`、`AQ_eq_zero_of_cubic`：`A_0=1`、`A_n=0`（`n ≥ 3`）。

这一步不依赖 `f` 的不可约性，也不用范数—结式恒等式。剩余的结构系数是
`A_1 = Σ_x η(f(x))`（易）与 `A_2 = q`（不可约情形需仿射平面特征和）。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-! ## 结式对模的依赖 -/

omit [Fintype k] [DecidableEq k] in
/-- 首一三次模 `f`、`deg P ≥ 3`：`Res(P,f) = (-1)^{deg P} Res(f,P%ₘf)`。

证明：`P = r + f·q`，`Res(f,P)` 的第二个参数加上 `f` 的倍式不改变结式
（`resultant_add_mul_right`）；再把 `Res(f,r)` 的阶数放缩到默认阶数，
最后用 `resultant_comm` 交换两个参数，符号是 `(-1)^{3 deg P} = (-1)^{deg P}`。 -/
theorem resultant_eq_sign_mul_resultant_mod {f P : k[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 3) (hn : 3 ≤ P.natDegree) :
    P.resultant f = (-1) ^ P.natDegree * f.resultant (P %ₘ f) := by
  classical
  set n := P.natDegree with hn_def
  set r := P %ₘ f with hr_def
  set q := P /ₘ f with hq_def
  have hdiv : r + f * q = P := by
    rw [hr_def, hq_def]
    exact modByMonic_add_div P f
  have hqdeg : q.natDegree + 3 ≤ n := by
    rw [hq_def, natDegree_divByMonic P hf, hn_def, hdeg]
    omega
  have hrdeg : r.natDegree < 3 := by
    rw [hr_def, ← hdeg]
    have hf1 : f ≠ 1 := by
      intro h1
      rw [h1] at hdeg
      norm_num at hdeg
    exact natDegree_modByMonic_lt P hf hf1
  have hc3 : f.coeff 3 = 1 := by
    rw [← hdeg]
    exact hf
  -- 第一步：`Res(f,P) = Res(f,r)`（相差 `f` 的倍式不改变结式）
  have hA : resultant f P 3 n = resultant f r 3 n := by
    conv_lhs => rw [← hdiv]
    exact resultant_add_mul_right (f := f) (g := r) (p := q) (m := 3) (n := n)
      hqdeg (by omega)
  -- 第二步：把第二个参数的阶数从 `n` 降到 `r.natDegree`
  have hrle : r.natDegree ≤ n := by omega
  have hB : resultant f r 3 n = f.resultant r := by
    conv_lhs => rw [show n = r.natDegree + (n - r.natDegree) from
      (Nat.add_sub_cancel' hrle).symm]
    rw [resultant_add_right_deg (f := f) (g := r) (m := 3) (n := r.natDegree)
      (k := n - r.natDegree) le_rfl]
    rw [hc3, one_pow, one_mul]
    rw [show (3 : ℕ) = f.natDegree from hdeg.symm]
  -- 第三步：交换两个参数
  have hsign : (-1 : k) ^ (n * 3) = (-1) ^ n := by
    rw [Nat.mul_comm n 3, pow_mul]
    norm_num
  calc P.resultant f = resultant P f n 3 := by
        rw [show (3 : ℕ) = f.natDegree from hdeg.symm]
    _ = (-1) ^ (n * 3) * resultant f P 3 n :=
        resultant_comm (f := P) (g := f) (m := n) (n := 3)
    _ = (-1) ^ n * resultant f P 3 n := by rw [hsign]
    _ = (-1) ^ n * resultant f r 3 n := by rw [hA]
    _ = (-1) ^ n * f.resultant r := by rw [hB]
    _ = (-1) ^ P.natDegree * f.resultant (P %ₘ f) := by rw [hn_def, hr_def]

/-- 统一特征在余类上的读数：
`χ_f(P) = η(-1)^{deg P} · η(Res(f, P %ₘ f))`。 -/
theorem chiResC_eq_sign_mul_eta_resultant_mod {f P : k[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 3) (hn : 3 ≤ P.natDegree) :
    chiResC f P = etaC k (-1) ^ P.natDegree * etaC k (f.resultant (P %ₘ f)) := by
  unfold chiResC chiRes
  rw [resultant_eq_sign_mul_resultant_mod hf hdeg hn, map_mul, map_pow]
  push_cast
  rw [← etaC_apply, ← etaC_apply]

/-! ## 低阶余类上的伸缩抵消 -/

omit [Fintype k] [DecidableEq k] in
/-- 低阶部分与数乘相容：`lowPartG (c • p) = C c * lowPartG p`。 -/
theorem lowPartG_smul (c : k) (p : Fin 3 → k) :
    lowPartG (c • p) = C c * lowPartG p := by
  unfold lowPartG
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

/-- **余类特征和为零**：对任意首一三次模 `f`，
`Σ_{deg r<3} η(Res(f,r)) = 0`。

取 `λ` 使 `η(λ)=-1`，则 `η(Res(f,λr)) = η(λ³)η(Res(f,r)) = -η(Res(f,r))`，
而 `r ↦ λr` 是低阶余类空间的置换，故总和等于自身的相反数。 -/
theorem sum_etaC_resultant_lowPart {f : k[X]} (hdeg : f.natDegree = 3)
    (hk : ringChar k ≠ 2) :
    (∑ p : Fin 3 → k, etaC k (f.resultant (lowPartG p))) = 0 := by
  classical
  obtain ⟨lam, hlam⟩ := quadraticChar_exists_neg_one (F := k) hk
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    have h0 : quadraticChar k (0 : k) = 0 := (quadraticChar_eq_zero_iff (F := k)).mpr rfl
    rw [h0] at hlam
    norm_num at hlam
  have heta : etaC k lam = -1 := by
    rw [etaC_apply, hlam]
    norm_num
  -- 齐次性：`Res(f, C lam * r) = lam^{deg f} Res(f, r) = lam³ Res(f, r)`
  have hscale : ∀ p : Fin 3 → k,
      etaC k (f.resultant (lowPartG (lam • p)))
        = etaC k lam * etaC k (f.resultant (lowPartG p)) := by
    intro p
    rw [lowPartG_smul]
    have hdm : (C lam * lowPartG p).natDegree = (lowPartG p).natDegree :=
      natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hlam0) (lowPartG p)
    have hres : f.resultant (C lam * lowPartG p)
        = lam ^ f.natDegree * f.resultant (lowPartG p) := by
      rw [show f.resultant (C lam * lowPartG p)
          = resultant f (C lam * lowPartG p) f.natDegree (lowPartG p).natDegree by
            simp [hdm]]
      exact resultant_C_mul_right (f := f) (g := lowPartG p) (m := f.natDegree)
        (n := (lowPartG p).natDegree) lam
    rw [hres, map_mul, map_pow, hdeg, heta]
    ring
  -- `p ↦ lam • p` 是置换
  have hinj : Function.Injective (fun p : Fin 3 → k => lam • p) := by
    intro p q hpq
    ext i
    have h := congrFun hpq i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    exact mul_left_cancel₀ hlam0 h
  have hbij : Function.Bijective (fun p : Fin 3 → k => lam • p) := by
    refine ⟨hinj, fun q => ⟨lam⁻¹ • q, ?_⟩⟩
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hlam0, one_mul]
  have hsum : (∑ p : Fin 3 → k, etaC k (f.resultant (lowPartG p)))
      = ∑ p : Fin 3 → k, etaC k (f.resultant (lowPartG (lam • p))) :=
    (hbij.sum_comp (fun q : Fin 3 → k => etaC k (f.resultant (lowPartG q)))).symm
  have hmul : (∑ p : Fin 3 → k, etaC k (f.resultant (lowPartG (lam • p))))
      = etaC k lam * (∑ p : Fin 3 → k, etaC k (f.resultant (lowPartG p))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => hscale p)
  have hfix : (∑ p : Fin 3 → k, etaC k (f.resultant (lowPartG p)))
      = etaC k lam * (∑ p : Fin 3 → k, etaC k (f.resultant (lowPartG p))) :=
    hsum.trans hmul
  rw [heta] at hfix
  have htwo : (2 : ℂ) * (∑ p : Fin 3 → k, etaC k (f.resultant (lowPartG p))) = 0 := by
    linear_combination hfix
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-! ## 每阶系数 -/

/-- `A_0 = 1`。 -/
theorem AQ_zero_of_cubic (f : k[X]) : AQ (chiResC f) 0 = 1 := by
  classical
  rw [AQ]
  have h : monicFinsetQ (k := k) 0 = {1} := by
    ext g
    rw [mem_monicFinsetQ, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hd⟩
      exact monic_eq_one_of_natDegree_zero_k hm hd
    · rintro rfl
      exact ⟨monic_one, natDegree_one⟩
  rw [h, Finset.sum_singleton, chiResC_one]

/-- `A_1 = Σ_x η(f(x))`：首一线性多项式 `X + c` 的结式是 `f(-c)`。 -/
theorem AQ_one_of_cubic {f : k[X]} :
    AQ (chiResC f) 1 = ∑ x : k, etaC k (f.eval x) := by
  classical
  rw [AQ, monicFinsetQ, Finset.sum_image (fun x _ y _ h => monicOfG_injective 1 h)]
  have hterm : ∀ a : Fin 1 → k, chiResC f (monicOfG 1 a) = etaC k (f.eval (-(a 0))) := by
    intro a
    have hpoly : monicOfG 1 a = X + C (a 0) := by
      unfold monicOfG
      simp
    rw [hpoly]
    unfold chiResC chiRes
    have hres : (X + C (a 0)).resultant f = f.eval (-(a 0)) := by simp
    rw [hres, etaC_apply]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  have hbij : Function.Bijective (fun a : Fin 1 → k => -(a 0)) := by
    constructor
    · intro a b h
      funext i
      fin_cases i
      have h0 : a 0 = b 0 := by simpa using congrArg Neg.neg h
      simpa using h0
    · intro x
      exact ⟨fun _ => -x, by simp⟩
  exact Fintype.sum_bijective (fun a : Fin 1 → k => -(a 0)) hbij
    (fun a : Fin 1 → k => etaC k (f.eval (-(a 0))))
    (fun x : k => etaC k (f.eval x)) (fun a => rfl)

/-- **`A_n = 0`**（`n ≥ 3`）对任意首一三次模成立。 -/
theorem AQ_eq_zero_of_cubic {f : k[X]} (hf : f.Monic) (hdeg : f.natDegree = 3)
    (hk : ringChar k ≠ 2) (n : ℕ) (hn : 3 ≤ n) :
    AQ (chiResC f) n = 0 := by
  classical
  rw [AQ, monicFinsetQ, Finset.sum_image (fun x _ y _ h => monicOfG_injective n h)]
  rw [sum_monicOfG_eq_sum_monicDegG hf hdeg n hn]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (b : Fin (n - 3) → k) (p : Fin 3 → k),
      chiResC f (monicDegMG f n b p)
        = etaC k (-1) ^ n * etaC k (f.resultant (lowPartG p)) := by
    intro b p
    have hd := natDegree_monicDegMG hf hdeg n hn b p
    have hmod := modByMonic_monicDegMG hf hdeg n b p
    rw [chiResC_eq_sign_mul_eta_resultant_mod hf hdeg (by omega : 3 ≤ (monicDegMG f n b p).natDegree)]
    rw [hmod, hd]
  simp only [hterm]
  have hinner : ∀ b : Fin (n - 3) → k,
      (∑ p : Fin 3 → k, etaC k (-1) ^ n * etaC k (f.resultant (lowPartG p))) = 0 := by
    intro b
    rw [← Finset.mul_sum, sum_etaC_resultant_lowPart hdeg hk, mul_zero]
  exact Finset.sum_eq_zero (fun b _ => hinner b)

end FormalDerivativeRiemann
