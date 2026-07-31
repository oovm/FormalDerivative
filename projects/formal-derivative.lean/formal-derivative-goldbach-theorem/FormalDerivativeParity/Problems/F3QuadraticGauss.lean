import FormalDerivativeParity.Problems.F3HitSieve
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NormNum.Prime

/-!
# 固定三元域上的二次特征与加法特征（路线 i 地基）

命中障碍（纸面 `simultaneous-lifts-and-trace.md` §4）的范数条件经
`F3HitSieve.isSquare_iff_norm_eq_one` 化为**二次特征**条件。本模块建立
计算迹-范数混合计数所需的最小特征和机器：

* `omega3`：本原三次单位根 $e^{2\pi i/3}$（`Complex.isPrimitiveRoot_exp`）；
* `psi`：$\mathbb F_3$ 的加法特征 $a\mapsto\omega^a$，含正交性
  $\sum_a\psi(ax)=3\,[x=0]$；
* `eta` / `chiTilde`：$\mathbb F_3$ 与 $\mathbb F_{3^n}$ 的二次特征
  （$\tilde\chi=\eta\circ N$，乘法性由 `Algebra.norm_mul` 直给）；
* `sum_chiTilde_eq_zero`：非平凡特征和为零（用循环群生成元 $g$ 的
  $\tilde\chi(g)=-1$ 平移配对）。

这些是证明 $|G|^2=3^n$（二次高斯和）与迹-范数精确计数的全部前置。
-/

noncomputable section

namespace FormalDerivativeParity

open Polynomial

/-- $\sum_{i<n}3^i=(3^n-1)/2$。 -/
private lemma sum_pow_three (n : ℕ) :
    (∑ i ∈ Finset.range n, (3 : ℕ) ^ i) = (3 ^ n - 1) / 2 := by
  have key : ∀ m : ℕ, (∑ i ∈ Finset.range m, (3 : ℕ) ^ i) * 2 + 1 = 3 ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Finset.sum_range_succ, Nat.add_mul, pow_succ]
        generalize (∑ i ∈ Finset.range m, (3 : ℕ) ^ i) = S at ih ⊢
        generalize (3 : ℕ) ^ m = P at ih ⊢
        omega
  have h := key n
  rw [Nat.mul_comm] at h
  generalize (∑ i ∈ Finset.range n, (3 : ℕ) ^ i) = S at h ⊢
  generalize (3 : ℕ) ^ n = P at h ⊢
  exact (Nat.div_eq_of_eq_mul_left (by norm_num : (0 : ℕ) < 2) (by omega)).symm

/-- 本原三次单位根 $\omega = e^{2\pi i/3}$。 -/
def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma isPrimitiveRoot_omega3 : IsPrimitiveRoot omega3 3 :=
  Complex.isPrimitiveRoot_exp 3 (by norm_num)

lemma omega3_pow_three : omega3 ^ 3 = (1 : ℂ) :=
  isPrimitiveRoot_omega3.pow_eq_one

lemma omega3_ne_one : omega3 ≠ (1 : ℂ) :=
  isPrimitiveRoot_omega3.ne_one (by decide)

private lemma omega3_pow_modEq (x : ℕ) : omega3 ^ (x % 3) = omega3 ^ x := by
  rw [← Nat.div_add_mod x 3, pow_add, pow_mul, omega3_pow_three, one_pow, one_mul]
  simp [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

private lemma omega3_pow_mod {m n : ℕ} (h : m ≡ n [MOD 3]) : omega3 ^ m = omega3 ^ n := by
  rw [← omega3_pow_modEq m, ← omega3_pow_modEq n, h]

/-- $\mathbb F_3$ 的加法特征 $\psi(a)=\omega^{a}$。 -/
def psi (a : ZMod 3) : ℂ := omega3 ^ a.val

lemma zmod3_one_ne_zero : (1 : ZMod 3) ≠ 0 := by decide

lemma zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide

lemma zmod3_neg_one_eq_two : (-1 : ZMod 3) = 2 := by decide

lemma zmod3_neg_two_eq_one : (-2 : ZMod 3) = 1 := by decide

lemma zmod3_two_sq : (2 : ZMod 3) ^ 2 = 1 := by decide

lemma zmod3_two_eq_neg_one : (2 : ZMod 3) = -1 := by decide

lemma zmod3_zero_ne_one : (0 : ZMod 3) ≠ 1 := by decide

lemma zmod3_zero_ne_two : (0 : ZMod 3) ≠ 2 := by decide

lemma zmod3_one_ne_two : (1 : ZMod 3) ≠ 2 := by decide

lemma zmod3_two_ne_one : (2 : ZMod 3) ≠ 1 := by decide

lemma psi_zero : psi 0 = 1 := by simp [psi, ZMod.val_zero]

lemma psi_one : psi 1 = omega3 := by
  unfold psi
  rw [show (1 : ZMod 3).val = 1 from by decide, pow_one]

lemma psi_two : psi 2 = omega3 ^ 2 := by
  unfold psi
  rw [show (2 : ZMod 3).val = 2 from by decide]

lemma psi_add (a b : ZMod 3) : psi (a + b) = psi a * psi b := by
  unfold psi
  rw [ZMod.val_add, ← pow_add, omega3_pow_modEq]

/-- $\psi(a)\ne1$ 当且仅当 $a\ne0$（非平凡加法特征）。 -/
lemma psi_ne_one {a : ZMod 3} (ha : a ≠ 0) : psi a ≠ (1 : ℂ) := by
  have hvals : a = 1 ∨ a = 2 := by
    have key : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
    exact key a ha
  rcases hvals with rfl | rfl
  · intro h
    rw [psi_one] at h
    exact omega3_ne_one h
  · intro h
    rw [psi_two] at h
    have h2 := congrArg (· * omega3) h
    rw [← pow_succ (n := 2), omega3_pow_three, one_mul] at h2
    exact omega3_ne_one h2.symm

/-- $\omega^2+\omega+1=0$。 -/
private lemma omega3_sq_add_omega3_add_one : omega3 ^ 2 + omega3 + 1 = (0 : ℂ) := by
  have h : (omega3 - 1) * (omega3 ^ 2 + omega3 + 1) = omega3 ^ 3 - 1 := by ring
  rw [omega3_pow_three, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero_of_ne omega3_ne_one)

lemma sum_ZMod_three (f : ZMod 3 → ℂ) :
    ∑ a : ZMod 3, f a = f 0 + f 1 + f 2 := by
  classical
  have hun : (Finset.univ : Finset (ZMod 3)) = ({0, 1, 2} : Finset (ZMod 3)) := by decide
  rw [hun, Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
    Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
    Finset.sum_singleton]
  simp [add_assoc]

/-- $\psi(0)+\psi(1)+\psi(2)=0$。 -/
lemma psi_sum_univ : ∑ a : ZMod 3, psi a = 0 := by
  rw [sum_ZMod_three, psi_zero, psi_one, psi_two]
  simpa [add_comm, add_left_comm, add_assoc] using omega3_sq_add_omega3_add_one

/-- 正交性：$x\ne0$ 时 $\sum_a\psi(ax)=0$。 -/
lemma psi_sum_eq_zero_of_ne (x : ZMod 3) (hx : x ≠ 0) :
    ∑ a : ZMod 3, psi (a * x) = 0 := by
  have hx1 : x = 1 ∨ x = 2 := by
    revert hx x
    decide
  rcases hx1 with rfl | rfl
  · simpa using psi_sum_univ
  · rw [sum_ZMod_three]
    have h0 : psi ((0 : ZMod 3) * 2) = psi 0 :=
      congrArg psi (by decide)
    have h1 : psi ((1 : ZMod 3) * 2) = psi 2 :=
      congrArg psi (by decide)
    have h2 : psi ((2 : ZMod 3) * 2) = psi 1 :=
      congrArg psi (by decide)
    rw [h0, h1, h2]
    have h := sum_ZMod_three psi
    rw [psi_sum_univ] at h
    rw [h]
    ring

/-- 正交性：$\sum_a\psi(ax)=3\,[x=0]$。 -/
lemma psi_sum_eq_ite (x : ZMod 3) :
    ∑ a : ZMod 3, psi (a * x) = if x = 0 then (3 : ℂ) else 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [psi_zero]
  · rw [if_neg hx, psi_sum_eq_zero_of_ne x hx]

/-- $\mathbb F_3^\times$ 的二次特征：$\eta(1)=1,\ \eta(2)=-1,\ \eta(0)=0$。 -/
def eta (a : ZMod 3) : ℂ := if a = 1 then 1 else if a = 2 then -1 else 0

lemma zmod3_eq_zero_one_two (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> tauto

lemma eta_zero : eta 0 = (0 : ℂ) := by
  unfold eta
  rw [if_neg (by decide : ¬((0 : ZMod 3) = 1)), if_neg (by decide : ¬((0 : ZMod 3) = 2))]

lemma eta_one : eta 1 = (1 : ℂ) := by
  unfold eta
  rw [if_pos rfl]

lemma eta_two : eta 2 = (-1 : ℂ) := by
  unfold eta
  rw [if_neg (by decide : ¬((2 : ZMod 3) = 1)), if_pos rfl]

private lemma eta_mul (a b : ZMod 3) : eta (a * b) = eta a * eta b := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by revert b; decide
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp [eta_zero, eta_one, eta_two, mul_comm, mul_zero, zero_mul, mul_one, one_mul,
      show (2 : ZMod 3) * 2 = 1 by decide, show (2 : ZMod 3) * 1 = 2 by decide,
      show (1 : ZMod 3) * 2 = 2 by decide]

/-- $\mathbb F_{3^n}$ 的二次特征：$\tilde\chi=\eta\circ N$。 -/
def chiTilde {n : ℕ} [NeZero n] (γ : FiniteField.Extension (ZMod 3) 3 n) : ℂ :=
  eta (Algebra.norm (ZMod 3) γ)

lemma chiTilde_mul {n : ℕ} [NeZero n]
    (x y : FiniteField.Extension (ZMod 3) 3 n) :
    chiTilde (x * y) = chiTilde x * chiTilde y := by
  unfold chiTilde
  rw [map_mul (Algebra.norm (ZMod 3)), eta_mul]

lemma chiTilde_ne_zero {n : ℕ} [NeZero n]
    (γ : FiniteField.Extension (ZMod 3) 3 n) (hγ : γ ≠ 0) :
    chiTilde γ ≠ 0 := by
  unfold chiTilde
  have hn : Algebra.norm (ZMod 3) γ ≠ 0 := by
    intro hz
    have h2 : Algebra.norm (ZMod 3) (γ * γ⁻¹) =
        Algebra.norm (ZMod 3) γ * Algebra.norm (ZMod 3) γ⁻¹ :=
      map_mul (Algebra.norm (ZMod 3)) _ _
    rw [show γ * γ⁻¹ = (1 : FiniteField.Extension (ZMod 3) 3 n) by field_simp, map_one] at h2
    rw [hz, zero_mul] at h2
    exact one_ne_zero h2
  have hvals : Algebra.norm (ZMod 3) γ = 1 ∨ Algebra.norm (ZMod 3) γ = 2 := by
    have key : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
    exact key _ hn
  rcases hvals with h | h <;>
    simp [h, eta, show (1 : ZMod 3) ≠ 2 by decide, show (2 : ZMod 3) ≠ 1 by decide]

/-- $\tilde\chi(0)=0$。 -/
lemma chiTilde_zero {n : ℕ} [NeZero n] :
    chiTilde (0 : FiniteField.Extension (ZMod 3) 3 n) = (0 : ℂ) := by
  unfold chiTilde
  rw [Algebra.norm_zero, eta_zero]

/-- $\tilde\chi(1)=1$。 -/
lemma chiTilde_one {n : ℕ} [NeZero n] :
    chiTilde (1 : FiniteField.Extension (ZMod 3) 3 n) = (1 : ℂ) := by
  unfold chiTilde
  rw [map_one, eta_one]

/-- 非零元素上二次特征取 $\pm1$：$\tilde\chi(\gamma)^2=1$。 -/
lemma chiTilde_sq {n : ℕ} [NeZero n]
    (γ : FiniteField.Extension (ZMod 3) 3 n) (hγ : γ ≠ 0) :
    chiTilde γ * chiTilde γ = (1 : ℂ) := by
  unfold chiTilde
  have hvals : Algebra.norm (ZMod 3) γ = 1 ∨ Algebra.norm (ZMod 3) γ = 2 := by
    have key : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
    refine key _ ?_
    intro hz
    have h1 : chiTilde γ = (0 : ℂ) := by
      unfold chiTilde
      rw [hz, eta_zero]
    exact chiTilde_ne_zero γ hγ h1
  rcases hvals with h | h
  · rw [h, eta_one]
    ring
  · rw [h, eta_two]
    ring

/-- 非平凡二次特征和为零：$\sum_{\gamma}\tilde\chi(\gamma)=0$。 -/
theorem sum_chiTilde_eq_zero {n : ℕ} [NeZero n] [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (hn : 0 < n) :
    ∑ γ : FiniteField.Extension (ZMod 3) 3 n, chiTilde γ = 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator
    (α := (FiniteField.Extension (ZMod 3) 3 n)ˣ)
  have hgo : orderOf g = 3 ^ n - 1 := by
    have h3card : Nat.card (ZMod 3) = 3 := by
      rw [Nat.card_eq_fintype_card, ZMod.card]
    have hcardL : Fintype.card (FiniteField.Extension (ZMod 3) 3 n) = 3 ^ n := by
      rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, h3card]
    have hM : Nat.card (FiniteField.Extension (ZMod 3) 3 n)ˣ = 3 ^ n - 1 := by
      rw [Nat.card_units, Nat.card_eq_fintype_card, hcardL]
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hM]
  -- 生成元是平方非剩余：$\tilde\chi(g)=-1$
  have hchi : chiTilde (g : FiniteField.Extension (ZMod 3) 3 n) = (-1 : ℂ) := by
    unfold chiTilde
    have hNg : Algebra.norm (ZMod 3) (g : FiniteField.Extension (ZMod 3) 3 n) ≠ 1 := by
      intro h
      have h2 := FiniteField.algebraMap_norm_eq_pow_sum (K := ZMod 3)
        (L := FiniteField.Extension (ZMod 3) 3 n) (g : FiniteField.Extension (ZMod 3) 3 n)
      have hfr : Module.finrank (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) = n := by
        have := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := n)
        simpa using this
      have h3card : Nat.card (ZMod 3) = 3 := by
        rw [Nat.card_eq_fintype_card, ZMod.card]
      rw [hfr, h3card, sum_pow_three] at h2
      have h1 : (g : FiniteField.Extension (ZMod 3) 3 n) ^ ((3 ^ n - 1) / 2) = 1 := by
        rw [← h2, h, map_one]
      have h1' : g ^ ((3 ^ n - 1) / 2) = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        exact h1
      have hdvd : orderOf g ∣ (3 ^ n - 1) / 2 := orderOf_dvd_of_pow_eq_one h1'
      rw [hgo] at hdvd
      have hp : 3 ≤ 3 ^ n := by
        have h2 : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
        simpa using Nat.pow_le_pow_right (by norm_num) h2
      refine absurd hdvd (Nat.not_dvd_of_pos_of_lt ?_ ?_) <;> omega
    have hN0 : Algebra.norm (ZMod 3) (g : FiniteField.Extension (ZMod 3) 3 n) ≠ 0 := by
      intro h
      have h2 : Algebra.norm (ZMod 3) ((g : FiniteField.Extension (ZMod 3) 3 n) *
          (g : FiniteField.Extension (ZMod 3) 3 n)⁻¹) =
          Algebra.norm (ZMod 3) (g : FiniteField.Extension (ZMod 3) 3 n) *
            Algebra.norm (ZMod 3) ((g : FiniteField.Extension (ZMod 3) 3 n))⁻¹ :=
        map_mul (Algebra.norm (ZMod 3)) _ _
      rw [show (g : FiniteField.Extension (ZMod 3) 3 n) *
          (g : FiniteField.Extension (ZMod 3) 3 n)⁻¹ = 1 by
        field_simp [Units.ne_zero], map_one] at h2
      rw [h, zero_mul] at h2
      exact one_ne_zero h2
    have hEq2 : Algebra.norm (ZMod 3) (g : FiniteField.Extension (ZMod 3) 3 n) = 2 := by
      have key : ∀ x : ZMod 3, x ≠ 0 → x ≠ 1 → x = 2 := by
        intro x hx0 hx1
        fin_cases x <;> tauto
      exact key (Algebra.norm (ZMod 3) (g : FiniteField.Extension (ZMod 3) 3 n)) hN0 hNg
    rw [hEq2]
    exact eta_two
  -- 平移配对：$\gamma\mapsto\gamma g$ 是双射且翻转特征值
  have h1 : ∑ γ : FiniteField.Extension (ZMod 3) 3 n, chiTilde γ =
      ∑ γ : FiniteField.Extension (ZMod 3) 3 n,
        chiTilde (γ * (g : FiniteField.Extension (ZMod 3) 3 n)) := by
    classical
    set e : Equiv (FiniteField.Extension (ZMod 3) 3 n)
        (FiniteField.Extension (ZMod 3) 3 n) :=
      { toFun := fun γ => γ * (g : FiniteField.Extension (ZMod 3) 3 n),
        invFun := fun δ => δ * ((g : FiniteField.Extension (ZMod 3) 3 n))⁻¹,
        left_inv := fun γ => by field_simp [Units.ne_zero],
        right_inv := fun δ => by field_simp [Units.ne_zero] }
    simpa [e] using (Equiv.sum_comp e (fun γ => chiTilde γ)).symm
  have h4 : ∑ γ : FiniteField.Extension (ZMod 3) 3 n, chiTilde γ =
      -∑ γ : FiniteField.Extension (ZMod 3) 3 n, chiTilde γ := by
    calc ∑ γ : FiniteField.Extension (ZMod 3) 3 n, chiTilde γ
        = ∑ γ : FiniteField.Extension (ZMod 3) 3 n,
            chiTilde (γ * (g : FiniteField.Extension (ZMod 3) 3 n)) := h1
      _ = ∑ γ : FiniteField.Extension (ZMod 3) 3 n,
            chiTilde γ * chiTilde (g : FiniteField.Extension (ZMod 3) 3 n) :=
          Finset.sum_congr rfl fun γ _ =>
            chiTilde_mul γ (g : FiniteField.Extension (ZMod 3) 3 n)
      _ = ∑ γ : FiniteField.Extension (ZMod 3) 3 n, chiTilde γ * (-1 : ℂ) := by
          rw [hchi]
      _ = (∑ γ : FiniteField.Extension (ZMod 3) 3 n, chiTilde γ) * (-1 : ℂ) := by
          rw [Finset.sum_mul]
      _ = -∑ γ : FiniteField.Extension (ZMod 3) 3 n, chiTilde γ := by
          ring
  have hS : (2 : ℂ) * ∑ γ : FiniteField.Extension (ZMod 3) 3 n, chiTilde γ = 0 := by
    rw [two_mul]
    rw [congrArg (∑ γ : FiniteField.Extension (ZMod 3) 3 n, chiTilde γ + ·) h4]
    simp
  exact (mul_eq_zero.mp hS).resolve_left (by norm_num)

end FormalDerivativeParity
