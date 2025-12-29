import FormalDerivativeRiemann.KummerThreePointCubic
import FormalDerivativeRiemann.KummerThreePointRH
import FormalDerivativeRiemann.GaussJacobiModulus

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `r = 3`、`m = 3` 分裂三次的 Jacobi 恒等式（逻辑块 S4）

设 `a, b, c : k` 互不相同，`D = (X−a)(X−b)(X−c)`。对 `φ³ = 1`，
记 `A_1 = Σ_{f 首一一次} φ(Res(f,D)) = Σ_x φ((x−a)(x−b)(x−c))`。
本文件证明第六十一轮规划中的显式恒等式

`1 + A_1 = φ(1/(h(1−h))) · J(φ,φ)`，`h = (b−c)/(b−a)`，

于是由 Jacobi 和模长 `‖J(φ,φ)‖ = √q` 得 `‖1 + A_1‖ = √q`。
这正是 r = 3 情形 RH 归约所需的唯一研究级输入。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-! ## `φ³ = 1` 的零延拓与 `φ(−1) = 1` -/

/-- `φ³ = 1` 时零延拓仍满足三次幂等于 `1`。 -/
theorem kummerChar_pow_three {φ : MulChar kˣ ℂ} (hφ3 : φ ^ 3 = 1) :
    (kummerChar φ : MulChar k ℂ) ^ 3 = 1 := by
  apply MulChar.ext'
  intro a
  by_cases ha : a = 0
  · subst ha
    rw [MulChar.pow_apply' _ (by norm_num), kummerChar_zero]
    simp
  · obtain ⟨u, rfl⟩ := isUnit_iff_ne_zero.mpr ha
    rw [MulChar.pow_apply' _ (by norm_num), kummerChar_apply_unit,
      MulChar.one_apply (R := k) (R' := ℂ) (x := (u : k)) (Units.isUnit u)]
    have h := DFunLike.congr_fun hφ3 u
    rw [MulChar.pow_apply' φ (by norm_num) u,
      MulChar.one_apply (R := kˣ) (R' := ℂ) (x := u)
        (isUnit_iff_exists_inv.mpr ⟨u⁻¹, mul_inv_cancel u⟩)] at h
    exact h

/-- `φ³ = 1` 时 `φ(−1) = 1`（奇数阶特征杀不掉 `−1`）。 -/
theorem kummerChar_neg_one_eq_one_of_pow_three {φ : MulChar kˣ ℂ} (hφ3 : φ ^ 3 = 1) :
    kummerChar φ (-1 : k) = 1 :=
  MulChar.val_neg_one_eq_one_of_odd_order (show Odd 3 by decide)
    (kummerChar_pow_three hφ3)

/-! ## `A_1` 写成仿射特征和 -/

/-- **一次 Euler 系数**：`A_1 = Σ_x φ((x−a)(x−b)(x−c))`。 -/
theorem AQ_one_split_cubic_eq_sum {a b c : k}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (φ : MulChar kˣ ℂ) (hφ3 : φ ^ 3 = 1) :
    AQ (kummerRes φ ((X - C a) * (X - C b) * (X - C c))) 1
      = ∑ x : k, kummerChar φ ((x - a) * (x - b) * (x - c)) := by
  classical
  have hneg : kummerChar φ (-1 : k) = 1 := kummerChar_neg_one_eq_one_of_pow_three hφ3
  rw [AQ, monicFinsetQ, Finset.sum_image (fun u _ v _ h => monicOfG_injective 1 h)]
  have hfac : ((X - C a) * (X - C b) * (X - C c) : k[X])
      = ∏ r ∈ ({a, b, c} : Finset k), (X - C r) := by
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
      Finset.prod_singleton]
    ring
  have hterm : ∀ u : Fin 1 → k,
      kummerRes φ ((X - C a) * (X - C b) * (X - C c)) (monicOfG 1 u)
        = kummerChar φ ((u 0 + a) * (u 0 + b) * (u 0 + c)) := by
    intro u
    unfold kummerRes
    rw [hfac,
      kummerChar_resultant_prod (s := ({a, b, c} : Finset k)) (φ := φ)
        (D := ∏ r ∈ ({a, b, c} : Finset k), (X - C r)) rfl (monic_monicOfG 1 u)]
    rw [natDegree_monicOfG]
    have hcard : ({a, b, c} : Finset k).card = 3 := by simp [hab, hac, hbc]
    rw [show (1 : ℕ) * ({a, b, c} : Finset k).card = 3 from by rw [hcard],
      show ((-1 : k) ^ (3 : ℕ)) = -1 from by norm_num]
    rw [hneg, one_mul]
    have heval : ∀ r ∈ ({a, b, c} : Finset k), (monicOfG 1 u).eval r = r + u 0 := by
      intro r _
      simp [monicOfG]
    have hprod : (∏ r ∈ ({a, b, c} : Finset k),
        kummerChar φ ((monicOfG 1 u).eval r))
        = ∏ r ∈ ({a, b, c} : Finset k), kummerChar φ (r + u 0) := by
      refine Finset.prod_congr rfl (fun r hr => ?_)
      rw [heval r hr]
    rw [hprod]
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
      Finset.prod_singleton]
    rw [← map_mul, ← map_mul]
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun u _ => hterm u)]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) k)
    (fun u : Fin 1 → k => kummerChar φ ((u 0 + a) * (u 0 + b) * (u 0 + c)))
    (fun x : k => kummerChar φ ((x + a) * (x + b) * (x + c))) (fun u => rfl)]
  rw [Fintype.sum_equiv (Equiv.neg k)
    (fun x : k => kummerChar φ ((x + a) * (x + b) * (x + c)))
    (fun x : k => kummerChar φ ((-x + a) * (-x + b) * (-x + c))) (fun x => by simp)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hx : (-x + a) * (-x + b) * (-x + c) = -((x - a) * (x - b) * (x - c)) := by ring
  rw [hx, show -((x - a) * (x - b) * (x - c))
      = (-1 : k) * ((x - a) * (x - b) * (x - c)) by ring, map_mul, hneg, one_mul]

/-! ## Möbius 换元 -/

/-- **主恒等式**：`1 + A_1 = φ(1/(h(1−h)))·J(φ,φ)`，`h = (b−c)/(b−a)`。 -/
theorem one_add_AQ_one_split_cubic_eq_jacobi {a b c : k}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (φ : MulChar kˣ ℂ) (hφ3 : φ ^ 3 = 1) :
    1 + AQ (kummerRes φ ((X - C a) * (X - C b) * (X - C c))) 1
      = kummerChar φ (1 / (((b - c) / (b - a)) * (1 - (b - c) / (b - a))))
          * jacobiSum (kummerChar φ) (kummerChar φ) := by
  classical
  set h : k := (b - c) / (b - a) with hh
  set χ : MulChar k ℂ := kummerChar φ with hχ
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h_ne_zero : h ≠ 0 := by
    rw [hh]
    exact div_ne_zero hbc' hba
  have h_ne_one : h ≠ 1 := by
    rw [hh]
    intro hEq
    have h1 : b - c = b - a := by
      field_simp [hba] at hEq
      exact hEq
    exact hac (sub_right_inj.mp h1).symm
  have h1h : 1 - h ≠ 0 := sub_ne_zero.mpr h_ne_one.symm
  have hden : h * (1 - h) ≠ 0 := mul_ne_zero h_ne_zero h1h
  rw [AQ_one_split_cubic_eq_sum hab hac hbc φ hφ3]
  let f : k → ℂ := fun x => χ ((x - a) * (x - b) * (x - c))
  have hfc : f c = 0 := by
    dsimp [f]
    have hzero : (c - a) * (c - b) * (c - c) = 0 := by ring
    rw [hzero, kummerChar_zero]
  have hsplit : (∑ x : k, f x) = ∑ x ∈ (Finset.univ.erase c), f x := by
    rw [← Finset.sum_erase_add (Finset.univ) f (Finset.mem_univ c), hfc, add_zero]
  have hbij : (∑ x ∈ (Finset.univ.erase c), f x)
      = ∑ t ∈ (Finset.univ.erase h),
          χ (1 / (h * (1 - h))) * (χ t * χ (1 - t)) := by
    refine Finset.sum_bij (fun x _ => h * (x - a) / (x - c)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      intro hEq
      have hxc : x - c ≠ 0 := sub_ne_zero.mpr hx
      have hxa : x - a = x - c := by
        field_simp [hxc, h_ne_zero] at hEq
        exact hEq
      exact hac (sub_right_inj.mp hxa)
    · intro x hx y hy hEq
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx hy
      have hxc : x - c ≠ 0 := sub_ne_zero.mpr hx
      have hyc : y - c ≠ 0 := sub_ne_zero.mpr hy
      have hmul : h * (x - a) * (y - c) = h * (y - a) * (x - c) := by
        field_simp [hxc, hyc, h_ne_zero] at hEq ⊢
        exact hEq
      have hmul' : (x - a) * (y - c) = (y - a) * (x - c) := by
        have h' : h * ((x - a) * (y - c)) = h * ((y - a) * (x - c)) := by
          rw [← mul_assoc, ← mul_assoc]
          exact hmul
        exact mul_left_cancel₀ h_ne_zero h'
      have hzero : (x - y) * (a - c) = 0 := by
        linear_combination hmul'
      have hac' : a - c ≠ 0 := sub_ne_zero.mpr hac
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hac')
    · intro t ht
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
      have hth : t - h ≠ 0 := sub_ne_zero.mpr ht
      refine ⟨(t * c - h * a) / (t - h), ?_, ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro hxc
        have h1 : t * c - h * a = c * (t - h) := by
          field_simp [hth] at hxc
          exact hxc
        have h2 : h * (c - a) = 0 := by
          linear_combination h1
        have hca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
        exact (mul_eq_zero.mp h2).elim h_ne_zero hca
      · have hca' : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
        have hx_a : (t * c - h * a) / (t - h) - a = t * (c - a) / (t - h) := by
          field_simp [hth]
          ring
        have hx_c : (t * c - h * a) / (t - h) - c = h * (c - a) / (t - h) := by
          field_simp [hth]
          ring
        rw [hx_a, hx_c]
        field_simp [hth, h_ne_zero, hca']
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
      have hxc : x - c ≠ 0 := sub_ne_zero.mpr hx
      set t : k := h * (x - a) / (x - c) with ht
      have hcube : (χ (x - c)) ^ 3 = 1 := by
        rw [← MulChar.pow_apply' χ (by norm_num : (3 : ℕ) ≠ 0) (x - c), hχ,
          kummerChar_pow_three hφ3]
        exact MulChar.one_apply (R := k) (R' := ℂ) (x := (x - c))
          (isUnit_iff_ne_zero.mpr hxc)
      have hhrel : h * (b - a) = b - c := by
        rw [hh]
        field_simp [hba]
      have hD : (x - a) * (x - b) * (x - c)
          = (x - c) ^ 3 * (t * (1 - t) / (h * (1 - h))) := by
        dsimp only [t]
        field_simp [hxc, hden]
        linear_combination (x - a) * hhrel
      dsimp [f]
      rw [hD, map_mul, map_pow, hcube, one_mul]
      have harg : t * (1 - t) / (h * (1 - h))
          = t * (1 - t) * (1 / (h * (1 - h))) := by
        field_simp [hden]
      rw [harg, map_mul, map_mul]
      ring
  rw [hsplit, hbij, ← Finset.mul_sum]
  have hJsplit : jacobiSum χ χ
      = (∑ t ∈ (Finset.univ.erase h), χ t * χ (1 - t)) + χ h * χ (1 - h) := by
    rw [jacobiSum, ← Finset.sum_erase_add (Finset.univ)
      (fun t : k => χ t * χ (1 - t)) (Finset.mem_univ h)]
  have hC : χ (1 / (h * (1 - h))) * (χ h * χ (1 - h)) = 1 := by
    rw [← map_mul, ← map_mul]
    have harg : 1 / (h * (1 - h)) * (h * (1 - h)) = 1 := by
      field_simp [hden]
    rw [harg, map_one]
  rw [hJsplit, mul_add, hC]
  exact add_comm _ _

/-- **模长**：`‖1 + A_1‖ = √q`（Jacobi 和精确模长）。 -/
theorem norm_one_add_AQ_one_split_cubic {a b c : k}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1) (hφ3 : φ ^ 3 = 1) :
    ‖1 + AQ (kummerRes φ ((X - C a) * (X - C b) * (X - C c))) 1‖
      = Real.sqrt (Fintype.card k) := by
  classical
  set h : k := (b - c) / (b - a) with hh
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h_ne_zero : h ≠ 0 := by
    rw [hh]
    exact div_ne_zero hbc' hba
  have h_ne_one : h ≠ 1 := by
    rw [hh]
    intro hEq
    have h1 : b - c = b - a := by
      field_simp [hba] at hEq
      exact hEq
    exact hac (sub_right_inj.mp h1).symm
  have h1h : 1 - h ≠ 0 := sub_ne_zero.mpr h_ne_one.symm
  have hden : h * (1 - h) ≠ 0 := mul_ne_zero h_ne_zero h1h
  have hφ2 : φ ^ 2 ≠ 1 := pow_two_ne_one_of_Xm φ hφ1 hφ3 (show Odd 3 by decide)
  have hk2 : (kummerChar φ : MulChar k ℂ) ^ 2 ≠ 1 := kummerChar_sq_ne_one φ hφ2
  have hkne : (kummerChar φ : MulChar k ℂ) ≠ 1 := by
    intro h
    apply hφ1
    apply MulChar.ext'
    intro u
    have hval : (kummerChar φ : MulChar k ℂ) (u : k) = (1 : MulChar k ℂ) (u : k) :=
      congrArg (fun χ : MulChar k ℂ => χ (u : k)) h
    rw [kummerChar_apply_unit,
      MulChar.one_apply (R := k) (R' := ℂ) (x := (u : k)) (Units.isUnit u)] at hval
    rw [hval, MulChar.one_apply (R := kˣ) (R' := ℂ) (x := u)
      (isUnit_iff_exists_inv.mpr ⟨u⁻¹, mul_inv_cancel u⟩)]
  have hmulne : (kummerChar φ : MulChar k ℂ) * kummerChar φ ≠ 1 := by
    rw [← pow_two]
    exact hk2
  obtain ⟨θ, hθ⟩ := Diagonal.exists_addChar_ne_one (F := k)
  rw [one_add_AQ_one_split_cubic_eq_jacobi hab hac hbc φ hφ3, norm_mul,
    PowerFiber.norm_apply_eq_one (χ := kummerChar φ) (a := 1 / (h * (1 - h)))
      (div_ne_zero one_ne_zero hden), one_mul]
  exact norm_jacobiSum (kummerChar φ) (kummerChar φ) hkne hkne hmulne θ hθ

end Kummer
end FormalDerivativeRiemann
