import FormalDerivativeRiemann.StepanovBlock
import FormalDerivativeRiemann.StepanovMultiplicity

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# Stepanov 递推层：`r = f^m (gU + V)` 的导数序列

设 `F` 为有限域，`q = #F`，`h = q / 2`，`g = f^h - 1`。对块空间中的
`U, V`，Stepanov 辅助多项式取

`r = f^m · (gU + V)`。

本文件建立导子化证明的递推骨架（普通导数版本，适用于 `m ≤ ringChar F`）：

* `stepPair`：一步递推
  `U_{j+1} = ((m-j)+h) f' U_j + f U_j'`、
  `V_{j+1} = (m-j) f' V_j + h f' U_j + f V_j'`；
* `iterate_derivative_main`：`derivative^[j] r = f^(m-j) (g U_j + V_j)`（`j ≤ m`）；
* `stepPair_mem_blockSpace`：块结构不变式
  `U_j, V_j ∈ blockSpace q N (b + 2j)`。

关键代数输入是 `f · g' = h (g+1) f'`（`g = f^h - 1`），它把 `f^(m-j) g'`
化简为 `f^(m-j-1) (g+1) f'`，使每一步只保留一个 `g` 因子，次数每步至多增加 2。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## 块空间的代数封闭性 -/

/-- 块空间对宽度单调：`b ≤ b' ⇒ blockSpace q N b ≤ blockSpace q N b'`。 -/
theorem blockSpace_mono_width {N b b' : ℕ} (hbb : b ≤ b') :
    blockSpace (F := F) (Fintype.card F) N b ≤
      blockSpace (F := F) (Fintype.card F) N b' := by
  intro p hp
  unfold blockSpace at hp ⊢
  refine Submodule.span_mono (fun x hx => ?_) hp
  rcases hx with ⟨⟨i, j⟩, rfl⟩
  exact ⟨⟨i, ⟨j.val, by omega⟩⟩, rfl⟩

/-- 块空间在乘以 `X^k` 下封闭，宽度增加 `k`（要求 `b + k < q`）。 -/
theorem X_pow_mul_mem_blockSpace {N b k : ℕ} (hk : b + k < Fintype.card F)
    {p : F[X]} (hp : p ∈ blockSpace (F := F) (Fintype.card F) N b) :
    X ^ k * p ∈ blockSpace (F := F) (Fintype.card F) N (b + k) := by
  unfold blockSpace at hp ⊢
  induction hp using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨⟨i, j⟩, rfl⟩
      have hj : j.val ≤ b := by have := j.isLt; omega
      have hjq : j.val + k < Fintype.card F := by omega
      rw [blockMon, Polynomial.X_pow_mul_monomial]
      have hexp : Fintype.card F * i.val + j.val + k
          = Fintype.card F * i.val + (j.val + k) := by omega
      rw [hexp]
      exact Submodule.subset_span ⟨⟨i, ⟨j.val + k, by omega⟩⟩, rfl⟩
  | zero => simp
  | add x y _ _ ihx ihy =>
      rw [mul_add]
      exact Submodule.add_mem _ ihx ihy
  | smul a x _ ih =>
      have h1 : X ^ k * (a • x) = a • (X ^ k * x) := by
        rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, ← mul_assoc,
          mul_comm (X ^ k) (Polynomial.C a), mul_assoc]
      rw [h1]
      exact Submodule.smul_mem _ a ih

/-- 块空间在乘以次数不超过 `d` 的多项式下封闭，宽度增加 `d`（要求 `b + d < q`）。 -/
theorem mul_mem_blockSpace_of_natDegree_le {N b d : ℕ} (hbd : b + d < Fintype.card F)
    {Q : F[X]} (hQ : Q.natDegree ≤ d)
    {p : F[X]} (hp : p ∈ blockSpace (F := F) (Fintype.card F) N b) :
    Q * p ∈ blockSpace (F := F) (Fintype.card F) N (b + d) := by
  have hQeq : Q = ∑ k ∈ Finset.range (d + 1), Polynomial.C (Q.coeff k) * X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow' Q (n := d + 1) (by omega)
  have hsum : Q * p = ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (Q.coeff k) * (X ^ k * p) := by
    conv_lhs => rw [hQeq]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hsum]
  refine Submodule.sum_mem _ (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  have hkd : k ≤ d := by omega
  have hbk : b + k ≤ b + d := by omega
  have hkq : b + k < Fintype.card F := by omega
  have h1 : X ^ k * p ∈ blockSpace (F := F) (Fintype.card F) N (b + k) :=
    X_pow_mul_mem_blockSpace (F := F) (N := N) hkq hp
  have h2 : X ^ k * p ∈ blockSpace (F := F) (Fintype.card F) N (b + d) :=
    blockSpace_mono_width (F := F) (N := N) hbk h1
  simpa [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ (Q.coeff k) h2

/-- 求导把块空间宽度降低一层：`p ∈ blockSpace q N R ⇒ p' ∈ blockSpace q N (R-1)`。

关键点在剩余类为 `0` 的块端点：`X^(q i)` 的导数为 `q i · X^(q i - 1) = 0`
（因为 `(q : F) = 0`），所以导数的支撑仍落在宽度 `R-1` 的块结构中。 -/
theorem derivative_mem_blockSpace {N R : ℕ}
    {p : F[X]} (hp : p ∈ blockSpace (F := F) (Fintype.card F) N R) :
    derivative p ∈ blockSpace (F := F) (Fintype.card F) N (R - 1) := by
  unfold blockSpace at hp ⊢
  induction hp using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨⟨i, j⟩, rfl⟩
      have hj : j.val ≤ R := by have := j.isLt; omega
      rw [blockMon, Polynomial.derivative_monomial, one_mul]
      by_cases hj0 : j.val = 0
      · have hcoef : ((Fintype.card F * i.val + j.val : ℕ) : F) = 0 := by
          rw [hj0, Nat.add_zero, Nat.cast_mul]
          have hq0 : ((Fintype.card F : ℕ) : F) = 0 := FiniteField.cast_card_eq_zero F
          rw [hq0, zero_mul]
        rw [hcoef, Polynomial.monomial_zero_right]
        exact Submodule.zero_mem _
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
        have hexp : Fintype.card F * i.val + j.val - 1
            = Fintype.card F * i.val + (j.val - 1) := by omega
        rw [hexp]
        have hgen : Polynomial.monomial
            (Fintype.card F * i.val + (j.val - 1)) (1 : F) ∈
            Submodule.span F (Set.range
              (blockMon (F := F) (Fintype.card F) (N := N) (b := R - 1))) :=
          Submodule.subset_span ⟨⟨i, ⟨j.val - 1, by omega⟩⟩, rfl⟩
        have hsm : Polynomial.monomial
            (Fintype.card F * i.val + (j.val - 1))
            ((Fintype.card F * i.val + j.val : ℕ) : F)
            = ((Fintype.card F * i.val + j.val : ℕ) : F) •
              Polynomial.monomial (Fintype.card F * i.val + (j.val - 1)) (1 : F) := by
          rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hsm]
        exact Submodule.smul_mem _ _ hgen
  | zero => rw [derivative_zero]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
      rw [derivative_add]
      exact Submodule.add_mem _ ihx ihy
  | smul a x _ ih =>
      rw [derivative_smul]
      exact Submodule.smul_mem _ a ih

/-! ## 递推序列 -/

/-- 递推一步：`(U, V) ↦ (U₁, V₁)`。 -/
noncomputable def stepPair (h m j : ℕ) (f : F[X]) (uv : F[X] × F[X]) : F[X] × F[X] :=
  (Polynomial.C (((m - j) + h : ℕ) : F) * derivative f * uv.1 + f * derivative uv.1,
   Polynomial.C ((m - j : ℕ) : F) * derivative f * uv.2
     + Polynomial.C (h : F) * derivative f * uv.1 + f * derivative uv.2)

/-- 递推序列 `(U_j, V_j)`，从 `(U_0, V_0) = (U, V)` 出发。 -/
noncomputable def stepIter (h m : ℕ) (f : F[X]) : ℕ → F[X] × F[X] → F[X] × F[X]
  | 0 => id
  | (j + 1) => fun uv => stepPair h m j f (stepIter h m f j uv)

@[simp] theorem stepIter_zero (h m : ℕ) (f : F[X]) (uv : F[X] × F[X]) :
    stepIter h m f 0 uv = uv := rfl

theorem stepIter_succ (h m j : ℕ) (f : F[X]) (uv : F[X] × F[X]) :
    stepIter h m f (j + 1) uv = stepPair h m j f (stepIter h m f j uv) := rfl

/-- `f · (f^h - 1)' = h (f^h - 1 + 1) f'`。 -/
theorem f_mul_derivative_g (h : ℕ) (hh : 0 < h) (f : F[X]) :
    f * derivative (f ^ h - 1) =
      Polynomial.C (h : F) * (f ^ h - 1 + 1) * derivative f := by
  have hderiv : derivative (f ^ h - 1) = derivative (f ^ h) := by
    rw [derivative_sub, derivative_one, sub_zero]
  rw [hderiv, Polynomial.derivative_pow]
  have hp : f * f ^ (h - 1) = f ^ h := by
    rw [← pow_succ']
    congr 1
    omega
  rw [← hp, sub_add_cancel]
  ring

/-- 一步代数恒等式：把 `f · g'` 的偏差单独分离出来。 -/
private theorem step_core (f g u v : F[X]) (a b : F) :
    C a * derivative f * (g * u + v)
        + f * (derivative g * u + g * derivative u + derivative v)
      = g * (C a * derivative f * u + C b * derivative f * u + f * derivative u)
        + (C a * derivative f * v + C b * derivative f * u + f * derivative v)
        + (f * derivative g - C b * (g + 1) * derivative f) * u := by
  ring

/-- 主递推恒等式：`derivative^[j] r = f^(m-j) (g U_j + V_j)`，`j ≤ m`。 -/
theorem iterate_derivative_main (h m : ℕ) (hh : 0 < h) {f : F[X]}
    (U V : F[X]) :
    ∀ j ≤ m,
      derivative^[j] (f ^ m * ((f ^ h - 1) * U + V)) =
        f ^ (m - j) * ((f ^ h - 1) * (stepIter h m f j (U, V)).1
          + (stepIter h m f j (U, V)).2) := by
  intro j hj
  induction j with
  | zero => simp [stepIter]
  | succ j ih =>
      have hj' : j ≤ m := by omega
      have hjm : j < m := by omega
      have hprev := ih hj'
      rw [Function.iterate_succ_apply', hprev, stepIter_succ]
      simp only [stepPair]
      -- 记号
      have hpow : f ^ (m - j) = f * f ^ (m - j - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have hms : m - (j + 1) = m - j - 1 := by omega
      have hmjcast : ((m - j + h : ℕ) : F) = ((m - j : ℕ) : F) + (h : F) := by
        push_cast
        ring
      -- 展开导数
      have hderivW : derivative
          ((f ^ h - 1) * (stepIter h m f j (U, V)).1
            + (stepIter h m f j (U, V)).2)
          = derivative (f ^ h - 1) * (stepIter h m f j (U, V)).1
            + (f ^ h - 1) * derivative (stepIter h m f j (U, V)).1
            + derivative (stepIter h m f j (U, V)).2 := by
        rw [derivative_add, derivative_mul]
      rw [derivative_mul, Polynomial.derivative_pow, hpow, hderivW, hms]
      -- 提取公共因子 `f^(m-j-1)`
      rw [show
        C ((m - j : ℕ) : F) * f ^ (m - j - 1) * derivative f
            * ((f ^ h - 1) * (stepIter h m f j (U, V)).1
              + (stepIter h m f j (U, V)).2)
          + f * f ^ (m - j - 1)
            * (derivative (f ^ h - 1) * (stepIter h m f j (U, V)).1
              + (f ^ h - 1) * derivative (stepIter h m f j (U, V)).1
              + derivative (stepIter h m f j (U, V)).2)
          = f ^ (m - j - 1)
            * (C ((m - j : ℕ) : F) * derivative f
                * ((f ^ h - 1) * (stepIter h m f j (U, V)).1
                  + (stepIter h m f j (U, V)).2)
              + f * (derivative (f ^ h - 1) * (stepIter h m f j (U, V)).1
                + (f ^ h - 1) * derivative (stepIter h m f j (U, V)).1
                + derivative (stepIter h m f j (U, V)).2)) from by ring]
      rw [step_core f (f ^ h - 1) (stepIter h m f j (U, V)).1
        (stepIter h m f j (U, V)).2 ((m - j : ℕ) : F) (h : F)]
      rw [f_mul_derivative_g h hh f]
      rw [hmjcast, Polynomial.C_add]
      ring

/-- 块结构不变式：`U_j, V_j ∈ blockSpace q N (b + 2j)`（`j ≤ m`）。 -/
theorem stepPair_mem_blockSpace {N b m h j : ℕ} (_hh : 0 < h) (hb : 1 ≤ b)
    {f : F[X]} (hfdeg : f.natDegree = 3)
    (hbq : b + 2 * m + 2 < Fintype.card F)
    {U V : F[X]}
    (hU : U ∈ blockSpace (F := F) (Fintype.card F) N b)
    (hV : V ∈ blockSpace (F := F) (Fintype.card F) N b)
    (hj : j ≤ m) :
    (stepIter h m f j (U, V)).1 ∈
        blockSpace (F := F) (Fintype.card F) N (b + 2 * j) ∧
      (stepIter h m f j (U, V)).2 ∈
        blockSpace (F := F) (Fintype.card F) N (b + 2 * j) := by
  have hf' : (derivative f).natDegree ≤ 2 := by
    have := Polynomial.natDegree_derivative_le f
    omega
  induction j with
  | zero =>
      simp only [stepIter_zero, Nat.mul_zero, Nat.add_zero]
      exact ⟨hU, hV⟩
  | succ j ih =>
      have hj' : j ≤ m := by omega
      have hjm : j < m := by omega
      obtain ⟨hUj, hVj⟩ := ih hj'
      -- 宽度预算
      have hbj : b + 2 * j + 2 < Fintype.card F := by omega
      -- 各乘积项
      have hUj' : derivative (stepIter h m f j (U, V)).1 ∈
          blockSpace (F := F) (Fintype.card F) N (b + 2 * j - 1) :=
        derivative_mem_blockSpace hUj
      have hVj' : derivative (stepIter h m f j (U, V)).2 ∈
          blockSpace (F := F) (Fintype.card F) N (b + 2 * j - 1) :=
        derivative_mem_blockSpace hVj
      have h1 : derivative f * (stepIter h m f j (U, V)).1 ∈
          blockSpace (F := F) (Fintype.card F) N (b + 2 * j + 2) := by
        have := mul_mem_blockSpace_of_natDegree_le (F := F) (N := N)
          (b := b + 2 * j) (d := 2) (by omega) hf' hUj
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have h2 : f * derivative (stepIter h m f j (U, V)).1 ∈
          blockSpace (F := F) (Fintype.card F) N (b + 2 * j + 2) := by
        have hb' : b + 2 * j - 1 + 3 = b + 2 * j + 2 := by omega
        have := mul_mem_blockSpace_of_natDegree_le (F := F) (N := N)
          (b := b + 2 * j - 1) (d := 3) (by omega) (le_of_eq hfdeg) hUj'
        rwa [hb'] at this
      have h3 : derivative f * (stepIter h m f j (U, V)).2 ∈
          blockSpace (F := F) (Fintype.card F) N (b + 2 * j + 2) := by
        have := mul_mem_blockSpace_of_natDegree_le (F := F) (N := N)
          (b := b + 2 * j) (d := 2) (by omega) hf' hVj
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have h4 : f * derivative (stepIter h m f j (U, V)).2 ∈
          blockSpace (F := F) (Fintype.card F) N (b + 2 * j + 2) := by
        have hb' : b + 2 * j - 1 + 3 = b + 2 * j + 2 := by omega
        have := mul_mem_blockSpace_of_natDegree_le (F := F) (N := N)
          (b := b + 2 * j - 1) (d := 3) (by omega) (le_of_eq hfdeg) hVj'
        rwa [hb'] at this
      constructor
      · -- U_{j+1}
        simp only [stepIter_succ, stepPair]
        rw [show b + 2 * (j + 1) = b + 2 * j + 2 by omega]
        have hsm := Submodule.smul_mem _ (((m - j) + h : ℕ) : F) h1
        have hadd := Submodule.add_mem _ hsm h2
        simpa [Polynomial.smul_eq_C_mul, mul_assoc] using hadd
      · -- V_{j+1}
        simp only [stepIter_succ, stepPair]
        rw [show b + 2 * (j + 1) = b + 2 * j + 2 by omega]
        have hadd := Submodule.add_mem _
          (Submodule.smul_mem _ ((m - j : ℕ) : F) h3)
          (Submodule.add_mem _ (Submodule.smul_mem _ (h : F) h1) h4)
        simpa [Polynomial.smul_eq_C_mul, mul_assoc, add_assoc] using hadd

end FormalDerivativeRiemann
