import FormalDerivativeRiemann.PolyQuadraticCharacter
import FormalDerivativeRiemann.GeneralCubicZetaGen
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# L 多项式的逆根分解与 Newton 恒等式

设 `F` 是奇特征有限域，`D ∈ F[X]` 首一、`d = deg D = 2g+1` 为奇数。本文件处理
蓝图“块 A”：把 L 多项式

`L_D(u) = Σ_{n<d} A_n u^n`，`A_n = AQ (chiResC D) n = Σ_{f 首一 deg n} η(res(f,D))`

在 `ℂ` 上分解为逆根乘积，并证明幂和恒等式。

## 主结果

* `AQ_chiResC_eq_zero`：`A_n = 0`（`n ≥ d`），即 `L_D` 次数 `≤ 2g`；
* `LPoly_eq_prod_roots`：`L_D(u) = ∏_{α ∈ roots R_D}(1 − α u)`，
  其中 `R_D = reflect (d−1) L_D` 是首一 `d−1` 次“逆序”多项式；
* `sum_pow_roots`：**Newton 恒等式** `Σ_α α^{j+1} = −B_{j+1}`。

证明思路：`uL'/L = Σ_j B_j u^j`（`double_countingQ` 的生成函数形式，
`Lser_mul_Bser`）与 `uL'/L = d·1 − Σ_j p_j u^j`（乘积求导，
`Lprod_mul_Pser`）在幂级数环 `ℂ⟦X⟧` 中比较系数。
-/

namespace FormalDerivativeRiemann

open Polynomial PowerSeries Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## 首一多项式上的求和与子类型求和 -/

/-- `monicFinsetQ` 与“首一 `n` 次多项式”子类型之间的等价。 -/
noncomputable def monicFinsetEquiv (n : ℕ) :
    ↥(monicFinsetQ (k := F) n) ≃ {f : F[X] // f.Monic ∧ f.natDegree = n} where
  toFun f := ⟨f.1, mem_monicFinsetQ.mp f.2⟩
  invFun f := ⟨f.1, mem_monicFinsetQ.mpr f.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem sum_monicFinsetQ (n : ℕ) (g : F[X] → ℂ) :
    (∑ f ∈ monicFinsetQ (k := F) n, g f)
      = ∑ f : {f : F[X] // f.Monic ∧ f.natDegree = n}, g f.1 := by
  classical
  rw [← Finset.sum_coe_sort (monicFinsetQ (k := F) n) g]
  exact Fintype.sum_equiv (monicFinsetEquiv (F := F) n) _ _ fun _ => rfl

/-- `AQ (chiResC D) n` 是 `η(res(f,D))` 在首一 `n` 次多项式上的和。 -/
theorem AQ_chiResC_eq (D : F[X]) (n : ℕ) :
    AQ (chiResC D) n
      = ∑ f : {f : F[X] // f.Monic ∧ f.natDegree = n},
          (quadraticChar F (Polynomial.resultant f.1 D) : ℂ) := by
  classical
  rw [AQ, sum_monicFinsetQ]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-! ## `A_n` 在 `n ≥ d` 处消失（结式对称 + 已有消失定理） -/

/-- **Dirichlet 系数在 `n ≥ d` 处为零**：`AQ (chiResC D) n = 0`（`n ≥ d`）。

与 `PolyQuadraticCharacter.sum_quadChar_resultant_eq_zero`（用 `res(D,f)`）只差
结式对称的符号 `η((−1)^{n d})`，对固定的 `n` 是常数。 -/
theorem AQ_chiResC_eq_zero {p : ℕ} [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    {D : F[X]} {d : ℕ} (hD : D.Monic) (hd : D.natDegree = d) (hod : Odd d) {n : ℕ}
    (hn : d ≤ n) : AQ (chiResC D) n = 0 := by
  classical
  have hd1 : 1 ≤ d := by obtain ⟨k, hk⟩ := hod; omega
  rw [AQ_chiResC_eq]
  have hsym : ∀ f : {f : F[X] // f.Monic ∧ f.natDegree = n},
      (quadraticChar F (Polynomial.resultant f.1 D) : ℂ)
        = (quadraticChar F ((-1) ^ (n * d) : F) : ℂ)
            * (quadraticChar F (Polynomial.resultant D f.1) : ℂ) := by
    intro f
    have hres : Polynomial.resultant f.1 D
        = (-1 : F) ^ (n * d) * Polynomial.resultant D f.1 := by
      rw [Polynomial.resultant_comm f.1 D f.1.natDegree D.natDegree, f.2.2, hd]
    have hm : quadraticChar F (Polynomial.resultant f.1 D)
        = quadraticChar F ((-1) ^ (n * d) : F) * quadraticChar F (Polynomial.resultant D f.1) := by
      rw [hres]
      exact (quadraticChar F).map_mul _ _
    rw [hm]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun f _ => hsym f, ← Finset.mul_sum]
  have h0 : (∑ f : {f : F[X] // f.Monic ∧ f.natDegree = n},
      quadraticChar F (Polynomial.resultant D f.1)) = 0 :=
    sum_quadChar_resultant_eq_zero hp2 hD hd hd1 hod hn
  have h0' : (∑ f : {f : F[X] // f.Monic ∧ f.natDegree = n},
      (quadraticChar F (Polynomial.resultant D f.1) : ℂ)) = 0 := by
    have hcast := congrArg (fun z : ℤ => (z : ℂ)) h0
    push_cast at hcast
    exact hcast
  rw [h0', mul_zero]

/-! ## L 多项式与它的逆序多项式 -/

/-- L 多项式 `L_D(u) = Σ_{n<d} A_n u^n`。 -/
noncomputable def LPoly (D : F[X]) (d : ℕ) : ℂ[X] :=
  ∑ n ∈ Finset.range d, Polynomial.C (AQ (chiResC D) n) * Polynomial.X ^ n

theorem coeff_LPoly (D : F[X]) (d n : ℕ) :
    (LPoly D d).coeff n = if n < d then AQ (chiResC D) n else 0 := by
  classical
  have hsum : ∀ s : Finset ℕ,
      (∑ k ∈ s, Polynomial.C (AQ (chiResC D) k) * Polynomial.X ^ k).coeff n
        = ∑ k ∈ s, (if n = k then AQ (chiResC D) k else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih,
        Polynomial.coeff_C_mul_X_pow]
  rw [LPoly, hsum, Finset.sum_ite_eq]
  simp only [Finset.mem_range]

theorem natDegree_LPoly_le (D : F[X]) (d : ℕ) : (LPoly D d).natDegree ≤ d - 1 := by
  classical
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · subst h0
    simp [LPoly]
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_LPoly, if_neg (by omega)]

/-- `LPoly` 的常数项是 `A_0 = 1`。 -/
theorem coeff_zero_LPoly {D : F[X]} {d : ℕ} (hd : 1 ≤ d) :
    (LPoly D d).coeff 0 = 1 := by
  rw [coeff_LPoly, if_pos (by omega), AQ_zero_gen (chiResC_one D)]

/-- 逆序（`reverse`）多项式 `R_D = reflect (d−1) L_D`：首一 `d−1` 次。 -/
noncomputable def RPoly (D : F[X]) (d : ℕ) : ℂ[X] := (LPoly D d).reflect (d - 1)

theorem coeff_RPoly {D : F[X]} {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : n ≤ d - 1) :
    (RPoly D d).coeff n = AQ (chiResC D) (d - 1 - n) := by
  have hlt : d - 1 - n < d := by omega
  rw [RPoly, Polynomial.coeff_reflect, Polynomial.revAt_le hn, coeff_LPoly, if_pos hlt]

theorem natDegree_RPoly {D : F[X]} {d : ℕ} (hd : 1 ≤ d) : (RPoly D d).natDegree = d - 1 := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [RPoly, Polynomial.coeff_reflect, Polynomial.revAt_eq_self_of_lt hm, coeff_LPoly,
      if_neg (by omega)]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_RPoly hd (le_refl (d - 1)), Nat.sub_self, AQ_zero_gen (chiResC_one D)]
    norm_num

theorem monic_RPoly {D : F[X]} {d : ℕ} (hd : 1 ≤ d) : (RPoly D d).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_RPoly hd,
    coeff_RPoly hd (le_refl (d - 1)), Nat.sub_self, AQ_zero_gen (chiResC_one D)]

theorem reverse_RPoly {D : F[X]} {d : ℕ} (hd : 1 ≤ d) :
    (RPoly D d).reverse = LPoly D d := by
  rw [Polynomial.reverse, natDegree_RPoly hd, RPoly, Polynomial.reflect_reflect]

/-! ## 逆序把 `∏(X − α)` 变成 `∏(1 − α u)` -/

theorem reverse_X_sub_C (a : ℂ) :
    Polynomial.reverse (Polynomial.X - Polynomial.C a) = 1 - Polynomial.C a * Polynomial.X := by
  ext n
  rw [Polynomial.reverse, Polynomial.natDegree_X_sub_C, Polynomial.coeff_reflect]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_C, Polynomial.coeff_X]
  rcases n with _ | _ | m
  · rw [show Polynomial.revAt 1 0 = 1 from rfl]
    norm_num
  · rw [show Polynomial.revAt 1 1 = 0 from rfl]
    norm_num
  · rw [Polynomial.revAt_eq_self_of_lt (by omega : 1 < m + 2)]
    norm_num

theorem reverse_prod_X_sub_C (s : Multiset ℂ) :
    Polynomial.reverse ((s.map fun a => Polynomial.X - Polynomial.C a).prod)
      = (s.map fun a => 1 - Polynomial.C a * Polynomial.X).prod := by
  induction s using Multiset.induction with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero,
      show (1 : ℂ[X]) = Polynomial.C 1 from Polynomial.C_1.symm, Polynomial.reverse_C]
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Polynomial.reverse_mul_of_domain, ih, reverse_X_sub_C]

/-- 逆序多项式的根数恰为 `d−1`。 -/
theorem card_roots_RPoly {D : F[X]} {d : ℕ} (hd : 1 ≤ d) :
    (RPoly D d).roots.card = d - 1 := by
  rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _), natDegree_RPoly hd]

theorem reverse_RPoly_eq_prod {D : F[X]} {d : ℕ} (hd : 1 ≤ d) :
    Polynomial.reverse (RPoly D d)
      = ((RPoly D d).roots.map fun a => 1 - Polynomial.C a * Polynomial.X).prod := by
  have hR : RPoly D d
      = ((RPoly D d).roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_RPoly hd)
      (by rw [card_roots_RPoly hd, natDegree_RPoly hd])).symm
  conv_lhs => rw [hR]
  rw [reverse_prod_X_sub_C]

/-- **逆根分解**：`L_D(u) = ∏_{α ∈ roots R_D}(1 − α u)`。 -/
theorem LPoly_eq_prod_roots {D : F[X]} {d : ℕ} (hd : 1 ≤ d) :
    LPoly D d
      = ((RPoly D d).roots.map fun a => 1 - Polynomial.C a * Polynomial.X).prod := by
  rw [← reverse_RPoly hd, reverse_RPoly_eq_prod hd]

/-! ## 幂级数：`uL'/L` 的两种展开 -/

/-- L 级数（作为幂级数）。 -/
noncomputable def Lser (D : F[X]) (d : ℕ) : ℂ⟦X⟧ := (LPoly D d : ℂ⟦X⟧)

/-- `Σ_j B_j u^{j-1}`：`uL'/L` 的系数序列。 -/
noncomputable def Bser (D : F[X]) : ℂ⟦X⟧ := PowerSeries.mk fun n => BQ (chiResC D) (n + 1)

/-- 乘积 `∏_{α ∈ s}(1 − α u)` 的幂级数版本。 -/
noncomputable def Lprod (s : Multiset ℂ) : ℂ⟦X⟧ :=
  (s.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod

/-- `A_n` 在 `n ≥ d` 处消失的一般形式 ⇒ `Lser` 的系数即 `A_n`。 -/
theorem coeff_Lser_gen {D : F[X]} {d : ℕ}
    (hvan : ∀ n, d ≤ n → AQ (chiResC D) n = 0) (n : ℕ) :
    PowerSeries.coeff n (Lser D d) = AQ (chiResC D) n := by
  rw [Lser, Polynomial.coeff_coe, coeff_LPoly]
  by_cases h : n < d
  · rw [if_pos h]
  · rw [if_neg h]
    exact (hvan n (by omega)).symm

theorem coeff_Lser {p : ℕ} [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) {D : F[X]} {d : ℕ}
    (hD : D.Monic) (hd : D.natDegree = d) (hod : Odd d) (n : ℕ) :
    PowerSeries.coeff n (Lser D d) = AQ (chiResC D) n :=
  coeff_Lser_gen (fun _ hn => AQ_chiResC_eq_zero hp2 hD hd hod hn) n

/-- 多项式乘积强制到幂级数与幂级数乘积一致。 -/
theorem coe_prod_one_sub (s : Multiset ℂ) :
    (((s.map fun a => 1 - Polynomial.C a * Polynomial.X).prod : ℂ[X]) : ℂ⟦X⟧) = Lprod s := by
  induction s using Multiset.induction with
  | empty => simp [Lprod]
  | cons a t ih => simp [Lprod, ih]

theorem Lser_eq_Lprod_roots {D : F[X]} {d : ℕ} (hd : 1 ≤ d) :
    Lser D d = Lprod (RPoly D d).roots := by
  rw [Lser, ← coe_prod_one_sub, ← LPoly_eq_prod_roots hd]

/-- `Σ_{α ∈ s} Σ_n α^n u^n`。 -/
noncomputable def Pser (s : Multiset ℂ) : ℂ⟦X⟧ := (s.map Gs).sum

theorem coeff_Pser (s : Multiset ℂ) (j : ℕ) :
    PowerSeries.coeff j (Pser s) = (s.map fun a => a ^ j).sum := by
  rw [Pser]
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih => simp [ih]

/-! ### `L·P = m·L − uL'` -/

theorem Lprod_mul_Pser (s : Multiset ℂ) :
    Lprod s * Pser s
      = PowerSeries.C (s.card : ℂ) * Lprod s - PowerSeries.X * (d⁄dX (Lprod s)) := by
  induction s using Multiset.induction with
  | empty => simp [Lprod, Pser]
  | cons a t ih =>
    have hL : Lprod (a ::ₘ t) = (1 - PowerSeries.C a * PowerSeries.X) * Lprod t := by
      simp [Lprod]
    have hP : Pser (a ::ₘ t) = Gs a + Pser t := by
      simp [Pser]
    have hderiv : d⁄dX (Lprod (a ::ₘ t))
        = -(PowerSeries.C a) * Lprod t
            + (1 - PowerSeries.C a * PowerSeries.X) * d⁄dX (Lprod t) := by
      rw [hL]
      have hleib := Derivation.leibniz (D := d⁄dX)
        (1 - PowerSeries.C a * PowerSeries.X) (Lprod t)
      simp only [smul_eq_mul] at hleib
      rw [hleib, derivative_one_sub_C_mul_X]
      ring
    rw [hderiv, hL, hP, Multiset.card_cons, Nat.cast_add, Nat.cast_one, map_add, map_one]
    have hg : Gs a * (1 - PowerSeries.C a * PowerSeries.X) = 1 := Gs_mul_one_sub a
    linear_combination (Lprod t) * hg + (1 - PowerSeries.C a * PowerSeries.X) * ih

/-! ### `L·B = L'` -/

/-- `Σ_{k<m} h (k+1) = Σ_{j ∈ [1,m]} h j`。 -/
theorem sum_range_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (h : ℕ → M) (m : ℕ) :
    (∑ k ∈ Finset.range m, h (k + 1)) = ∑ j ∈ Finset.Icc 1 m, h j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

/-- 反二对角线和的重写：`Σ_{i+j=n} A_i B_{j+1} = Σ_{j=1}^{n+1} B_j A_{n+1-j}`。 -/
theorem sum_antidiag_eq_sum_Icc (A B : ℕ → ℂ) (n : ℕ) :
    (∑ q ∈ Finset.antidiagonal n, A q.1 * B (q.2 + 1))
      = ∑ j ∈ Finset.Icc 1 (n + 1), B j * A (n + 1 - j) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A i * B (j + 1))]
  have h1 : (∑ k ∈ Finset.range (n + 1), A k * B (n - k + 1))
      = ∑ k ∈ Finset.range (n + 1), A (n - k) * B (k + 1) := by
    rw [← Finset.sum_range_reflect (fun k => A (n - k) * B (k + 1)) (n + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [show n + 1 - 1 - j = n - j from by omega, show n - (n - j) = j from by omega]
  rw [h1]
  have h2 : (∑ k ∈ Finset.range (n + 1), A (n - k) * B (k + 1))
      = ∑ j ∈ Finset.Icc 1 (n + 1), B j * A (n + 1 - j) := by
    rw [← sum_range_succ_eq_sum_Icc (fun j => B j * A (n + 1 - j)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show n + 1 - (k + 1) = n - k from by omega]
    ring
  rw [h2]

/-- **`L·B = L'`（消失性版本）**：`uL'/L = Σ_j B_j u^{j-1}`。 -/
theorem Lser_mul_Bser_gen {D : F[X]} {d : ℕ} (hpos : 0 < D.natDegree)
    (hvan : ∀ n, d ≤ n → AQ (chiResC D) n = 0) :
    Lser D d * Bser D = d⁄dX (Lser D d) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
  have hterm : (∑ q ∈ Finset.antidiagonal n,
        PowerSeries.coeff q.1 (Lser D d) * PowerSeries.coeff q.2 (Bser D))
      = ∑ q ∈ Finset.antidiagonal n,
          AQ (chiResC D) q.1 * BQ (chiResC D) (q.2 + 1) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [coeff_Lser_gen hvan, Bser, PowerSeries.coeff_mk]
  rw [hterm, sum_antidiag_eq_sum_Icc]
  have hdc := double_countingQ (chiResC_one D) (fun P Q => chiResC_mul D P Q hpos) (n + 1)
    (by omega)
  rw [← hdc, coeff_Lser_gen hvan]
  push_cast
  ring

/-- **`L·B = L'`**：`uL'/L = Σ_j B_j u^{j-1}`（`double_countingQ` 的生成函数形式）。 -/
theorem Lser_mul_Bser {p : ℕ} [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) {D : F[X]} {d : ℕ}
    (hD : D.Monic) (hd : D.natDegree = d) (hod : Odd d) :
    Lser D d * Bser D = d⁄dX (Lser D d) := by
  have hpos : 0 < D.natDegree := by
    rw [hd]
    obtain ⟨k, hk⟩ := hod
    omega
  exact Lser_mul_Bser_gen hpos (fun _ hn => AQ_chiResC_eq_zero hp2 hD hd hod hn)

/-! ### 主定理：幂和恒等式 -/

theorem Pser_roots_eq_gen {D : F[X]} {d : ℕ} (hpos : 0 < D.natDegree)
    (hvan : ∀ n, d ≤ n → AQ (chiResC D) n = 0) (hd1 : 1 ≤ d) :
    Pser (RPoly D d).roots
      = PowerSeries.C ((RPoly D d).roots.card : ℂ) - PowerSeries.X * Bser D := by
  have hL : Lser D d = Lprod (RPoly D d).roots := Lser_eq_Lprod_roots hd1
  have hB : Lser D d * Bser D = d⁄dX (Lser D d) := Lser_mul_Bser_gen hpos hvan
  have h0 : PowerSeries.constantCoeff (Lser D d) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_Lser_gen hvan,
      AQ_zero_gen (chiResC_one D)]
  have h0' : PowerSeries.constantCoeff (Lser D d) ≠ 0 := by rw [h0]; norm_num
  have key : Lser D d * Pser (RPoly D d).roots
      = Lser D d * (PowerSeries.C ((RPoly D d).roots.card : ℂ) - PowerSeries.X * Bser D) := by
    rw [hL, Lprod_mul_Pser, ← hL]
    rw [show Lser D d * (PowerSeries.C ((RPoly D d).roots.card : ℂ) - PowerSeries.X * Bser D)
        = PowerSeries.C ((RPoly D d).roots.card : ℂ) * Lser D d
            - PowerSeries.X * (Lser D d * Bser D) by ring, hB]
  calc Pser (RPoly D d).roots
      = (Lser D d)⁻¹ * (Lser D d * Pser (RPoly D d).roots) := by
          rw [← mul_assoc, PowerSeries.inv_mul_cancel _ h0', one_mul]
    _ = (Lser D d)⁻¹
          * (Lser D d * (PowerSeries.C ((RPoly D d).roots.card : ℂ) - PowerSeries.X * Bser D)) := by
          rw [key]
    _ = PowerSeries.C ((RPoly D d).roots.card : ℂ) - PowerSeries.X * Bser D := by
          rw [← mul_assoc, PowerSeries.inv_mul_cancel _ h0', one_mul]

theorem Pser_roots_eq {p : ℕ} [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) {D : F[X]} {d : ℕ}
    (hD : D.Monic) (hd : D.natDegree = d) (hod : Odd d) (hd1 : 1 ≤ d) :
    Pser (RPoly D d).roots
      = PowerSeries.C ((RPoly D d).roots.card : ℂ) - PowerSeries.X * Bser D := by
  have hpos : 0 < D.natDegree := by
    rw [hd]
    obtain ⟨k, hk⟩ := hod
    omega
  exact Pser_roots_eq_gen hpos (fun _ hn => AQ_chiResC_eq_zero hp2 hD hd hod hn) hd1

/-- **Newton 恒等式（逆根幂和，消失性版本）**：`Σ_{α ∈ roots R_D} α^{j+1} = −B_{j+1}`。 -/
theorem sum_pow_roots_gen {D : F[X]} {d : ℕ} (hpos : 0 < D.natDegree)
    (hvan : ∀ n, d ≤ n → AQ (chiResC D) n = 0) (hd1 : 1 ≤ d) (j : ℕ) :
    ((RPoly D d).roots.map fun a => a ^ (j + 1)).sum = -BQ (chiResC D) (j + 1) := by
  have hP := Pser_roots_eq_gen hpos hvan hd1
  have h := congrArg (PowerSeries.coeff (j + 1)) hP
  rw [coeff_Pser] at h
  rw [map_sub, PowerSeries.coeff_C, if_neg (by omega), zero_sub,
    show PowerSeries.coeff (j + 1) (PowerSeries.X * Bser D) = BQ (chiResC D) (j + 1) from by
      rw [PowerSeries.coeff_succ_X_mul, Bser, PowerSeries.coeff_mk]] at h
  rw [h]

/-- **Newton 恒等式（逆根幂和）**：`Σ_{α ∈ roots R_D} α^{j+1} = −B_{j+1}`。 -/
theorem sum_pow_roots {p : ℕ} [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) {D : F[X]} {d : ℕ}
    (hD : D.Monic) (hd : D.natDegree = d) (hod : Odd d) (hd1 : 1 ≤ d) (j : ℕ) :
    ((RPoly D d).roots.map fun a => a ^ (j + 1)).sum = -BQ (chiResC D) (j + 1) := by
  have hpos : 0 < D.natDegree := by
    rw [hd]
    obtain ⟨k, hk⟩ := hod
    omega
  exact sum_pow_roots_gen hpos (fun _ hn => AQ_chiResC_eq_zero hp2 hD hd hod hn) hd1 j

end FormalDerivativeRiemann
