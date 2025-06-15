import FormalDerivativeRiemann.BombieriStepanov
import FormalDerivativeRiemann.OddCharEuler

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# Bombieri 辅助函数的显式构造

在 `y² = f(x)`（`deg f = 3`）的仿射函数模型 `CFunc f` 上实现 Bombieri 的
Frobenius 幂构造。设 `q = #F = e²`（`e = p^μ`），`n = e-1`，`m = e+2`。

* `smono i`：单项式 `1, x, y, x², xy, …`，极点阶 `0, 2, 3, 4, 5, …`；
* `Param t`：系数空间 `A`（次数 `< t/2+1`）与 `B`（次数 `< (t-3)/2+1`），
  基数 `q^t`；
* `delta`：`b ↦ Σ b_i^{p^μ} s_i`，落在 `Param (p^μ n + m)`；
* `Wof`：`c ↦ Σ c_i s_i^{p^μ}`。

由维数比较 `n·m > p^μ n + m` 得到非零核元素，其 `W` 非零、极点阶
`≤ q + 3e - 1`，并在整条曲线的 `F_q`-点上消失。零点计数给出
`N_aff ≤ q + 3e - 1`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

universe u

namespace CFunc

variable {f : F[X]}

/-! ## 单项式序列 -/

/-- 单项式 `s_i`：`s_0 = 1`、`s_(2k-1) = x^k`、`s_(2k) = y·x^(k-1)`（`k ≥ 1`）。 -/
noncomputable def smono (i : ℕ) : CFunc f :=
  if i = 0 then ⟨1, 0⟩
  else if i % 2 = 1 then ⟨X ^ ((i + 1) / 2), 0⟩
  else ⟨0, X ^ (i / 2 - 1)⟩

@[simp] theorem smono_zero : smono (f := f) 0 = ⟨1, 0⟩ := by
  simp [smono]

theorem smono_odd {i : ℕ} (hi : i % 2 = 1) :
    smono (f := f) i = ⟨X ^ ((i + 1) / 2), 0⟩ := by
  have hi0 : i ≠ 0 := by
    intro h
    rw [h] at hi
    norm_num at hi
  simp [smono, hi0, hi]

theorem smono_even {i : ℕ} (hi : i ≠ 0) (h2 : i % 2 ≠ 1) :
    smono (f := f) i = ⟨0, X ^ (i / 2 - 1)⟩ := by
  simp [smono, hi, h2]

/-- 奇指标的范数：`normPoly s_(2k-1) = X^(2k)`。 -/
theorem normPoly_smono_odd {i : ℕ} (hi : i % 2 = 1) :
    normPoly (smono (f := f) i) = X ^ (i + 1) := by
  have hX : ((X : F[X]) ^ ((i + 1) / 2)) ^ 2 = X ^ (i + 1) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [smono_odd hi]
  simp only [normPoly]
  rw [hX]
  simp

/-- 偶指标的范数：`normPoly s_(2k) = -(f·X^(2k-2))`。 -/
theorem normPoly_smono_even {i : ℕ} (hi : i ≠ 0) (h2 : i % 2 ≠ 1) :
    normPoly (smono (f := f) i) = -(f * X ^ (i - 2)) := by
  have hX : ((X : F[X]) ^ (i / 2 - 1)) ^ 2 = X ^ (i - 2) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [smono_even hi h2]
  simp only [normPoly]
  rw [hX]
  simp

/-- 单项式的极点阶：`s_0` 为 `0`，`s_i`（`i ≥ 1`）为 `i+1`。 -/
theorem poleOrder_smono (hdeg : f.natDegree = 3) {i : ℕ} (hi : 1 ≤ i) :
    poleOrder (smono (f := f) i) = i + 1 := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · -- 偶指标
    unfold poleOrder
    rw [normPoly_smono_even (by omega) (by omega), natDegree_neg]
    have hf : f ≠ 0 := by
      intro hf0
      rw [hf0, natDegree_zero] at hdeg
      omega
    have hX : (X : F[X]) ^ (i - 2) ≠ 0 := pow_ne_zero _ X_ne_zero
    rw [Polynomial.natDegree_mul hf hX, natDegree_X_pow, hdeg]
    omega
  · -- 奇指标
    unfold poleOrder
    rw [normPoly_smono_odd h, natDegree_X_pow]

theorem poleOrder_smono_zero :
    poleOrder (smono (f := f) 0) = 0 := by
  unfold poleOrder
  rw [smono_zero]
  simp [normPoly]

/-- `i ≥ 1` 时单项式的范数非零。 -/
theorem normPoly_smono_ne_zero (hdeg : f.natDegree = 3) {i : ℕ} (hi : 1 ≤ i) :
    normPoly (smono (f := f) i) ≠ 0 := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [normPoly_smono_even (by omega) (by omega)]
    have hf : f ≠ 0 := by
      intro hf0
      rw [hf0, natDegree_zero] at hdeg
      omega
    exact neg_ne_zero.mpr (mul_ne_zero hf (pow_ne_zero _ X_ne_zero))
  · rw [normPoly_smono_odd h]
    exact pow_ne_zero _ X_ne_zero

/-- 任意指标的单项式范数非零。 -/
theorem normPoly_smono_ne_zero' (hdeg : f.natDegree = 3) (i : ℕ) :
    normPoly (smono (f := f) i) ≠ 0 := by
  by_cases hi : i = 0
  · subst hi
    rw [smono_zero]
    simp [normPoly]
  · exact normPoly_smono_ne_zero hdeg (by omega)

/-- 零函数的极点阶为 `0`。 -/
theorem poleOrder_zero : poleOrder (0 : CFunc f) = 0 := by
  unfold poleOrder
  simp [normPoly]

/-- 取负不改变范数。 -/
theorem normPoly_neg (u : CFunc f) : normPoly (-u) = normPoly u := by
  unfold normPoly
  simp only [neg_A, neg_B]
  ring

/-- 取负不改变极点阶。 -/
theorem poleOrder_neg (u : CFunc f) : poleOrder (-u) = poleOrder u := by
  unfold poleOrder
  rw [normPoly_neg]

/-- 零乘。 -/
theorem mul_zero' (u : CFunc f) : mul (0 : CFunc f) u = 0 := by
  apply ext <;> simp [mul]

/-- 乘法零元。 -/
theorem mul_zero_right (u : CFunc f) : mul u (0 : CFunc f) = 0 := by
  apply ext <;> simp [mul]

/-- 求值：零。 -/
@[simp] theorem eval_zero (x y : F) : eval (0 : CFunc f) x y = 0 := by
  simp [eval]

/-- 求值：加法。 -/
theorem eval_add' (u v : CFunc f) (x y : F) :
    eval (u + v) x y = eval u x y + eval v x y :=
  eval_add u v x y

/-- 求值：负。 -/
theorem eval_neg (u : CFunc f) (x y : F) : eval (-u) x y = -eval u x y := by
  unfold eval
  simp only [neg_A, neg_B, Polynomial.eval_neg]
  ring

/-- 求值：减法。 -/
theorem eval_sub' (u v : CFunc f) (x y : F) :
    eval (u - v) x y = eval u x y - eval v x y := by
  rw [sub_eq_add_neg, eval_add', eval_neg]
  ring

/-- 求值：有限和。 -/
theorem eval_sum {ι : Type*} (s : Finset ι) (u : ι → CFunc f) (x y : F) :
    eval (∑ i ∈ s, u i) x y = ∑ i ∈ s, eval (u i) x y := by
  classical
  revert u
  induction s using Finset.induction_on with
  | empty =>
      intro u
      simp [eval]
  | insert a s ha ih =>
      intro u
      rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add', ih]

/-- 和的极点阶上界。 -/
theorem poleOrder_sum_le_of_forall_le (hdeg : f.natDegree = 3) {ι : Type*}
    (s : Finset ι) (u : ι → CFunc f) {M : ℕ} (h : ∀ i ∈ s, poleOrder (u i) ≤ M) :
    poleOrder (∑ i ∈ s, u i) ≤ M := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      simp [poleOrder_zero]
  | insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      have h1 : poleOrder (u a) ≤ M := h a (by simp)
      have h2 : poleOrder (∑ i ∈ s, u i) ≤ M := ih (fun i hi => h i (by simp [hi]))
      exact (poleOrder_add_le hdeg (u a) (∑ i ∈ s, u i)).trans (max_le h1 h2)

/-- **严格支配的有限和**：若 `s` 中除 `i₀` 外的项极点阶都严格小于 `i₀` 项，
且 `i₀` 项范数非零，则和的极点阶等于 `i₀` 项的极点阶。 -/
theorem poleOrder_sum_eq_of_dominant (hdeg : f.natDegree = 3) {ι : Type*}
    (s : Finset ι) (u : ι → CFunc f) {i₀ : ι}
    (hi₀ : i₀ ∈ s) (hn : normPoly (u i₀) ≠ 0)
    (h : ∀ i ∈ s, i ≠ i₀ → poleOrder (u i) < poleOrder (u i₀)) :
    poleOrder (∑ i ∈ s, u i) = poleOrder (u i₀) := by
  classical
  revert hi₀ hn h
  induction s using Finset.induction_on with
  | empty =>
      intro hi₀ _ _
      simp at hi₀
  | insert a s ha ih =>
      intro hi₀ hn h
      rw [Finset.sum_insert ha]
      by_cases hai : a = i₀
      · subst hai
        by_cases hs : s = ∅
        · subst hs
          simp
        · have hpos : 0 < poleOrder (u a) := by
            obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
            have hlt := h i (by simp [hi]) (by rintro rfl; exact ha hi)
            omega
          have hT : poleOrder (∑ i ∈ s, u i) < poleOrder (u a) := by
            have hle : poleOrder (∑ i ∈ s, u i) ≤ poleOrder (u a) - 1 := by
              refine poleOrder_sum_le_of_forall_le hdeg s u (M := poleOrder (u a) - 1) ?_
              intro i hi
              have hlt := h i (by simp [hi]) (by rintro rfl; exact ha hi)
              omega
            omega
          exact poleOrder_add_of_gt hdeg hn hT
      · have hi₀s : i₀ ∈ s := by
          rcases Finset.mem_insert.mp hi₀ with h' | h'
          · exact absurd h'.symm hai
          · exact h'
        have ih' := ih hi₀s hn (fun i hi hii => h i (by simp [hi]) hii)
        have hT_eq : poleOrder (∑ i ∈ s, u i) = poleOrder (u i₀) := ih'
        have hdom : poleOrder (u a) < poleOrder (∑ i ∈ s, u i) := by
          rw [hT_eq]
          exact h a (by simp) hai
        have hnT : normPoly (∑ i ∈ s, u i) ≠ 0 := by
          intro hzero
          have hz : (∑ i ∈ s, u i) = 0 := by
            obtain ⟨hA0, hB0⟩ := (normPoly_eq_zero_iff hdeg (∑ i ∈ s, u i)).mp hzero
            apply ext
            · rw [hA0]; simp
            · rw [hB0]; simp
          rw [hz, poleOrder_zero] at hT_eq
          have hlt := h a (by simp) hai
          omega
        have hsum : poleOrder ((∑ i ∈ s, u i) + u a) = poleOrder (∑ i ∈ s, u i) :=
          poleOrder_add_of_gt hdeg hnT hdom
        rw [add_comm, hsum, hT_eq]

end CFunc

/-! ## 参数空间 -/

/-- 极点阶参数空间：`A` 的次数 `< t/2+1`，`B` 的次数 `< (t-3)/2+1`。 -/
abbrev Param (F : Type u) [Semiring F] (t : ℕ) : Type u :=
  Polynomial.degreeLT F (t / 2 + 1) × Polynomial.degreeLT F ((t - 3) / 2 + 1)

namespace Param

variable {t : ℕ}

/-- `degreeLT` 的有限性（经与函数空间的线性等价）。 -/
noncomputable instance instFintypeDegreeLT (n : ℕ) : Fintype (Polynomial.degreeLT F n) :=
  Fintype.ofEquiv (Fin n → F) (Polynomial.degreeLTEquiv F n).toEquiv.symm

/-- `degreeLT` 的基数：`q^n`。 -/
theorem card_degreeLT (n : ℕ) :
    Fintype.card (Polynomial.degreeLT F n) = Fintype.card F ^ n := by
  have h := Fintype.card_congr (Polynomial.degreeLTEquiv F n).toEquiv
  simpa [Fintype.card_fun] using h

noncomputable instance : Fintype (Param F t) := by
  unfold Param
  infer_instance

/-- 参数对应的仿射函数 `A + yB`。 -/
noncomputable def toCFunc (f : F[X]) (b : Param F t) : CFunc f :=
  ⟨(b.1 : F[X]), (b.2 : F[X])⟩

/-- 极点阶不超过 `P` 时 `A` 分量落在 `degreeLT`。 -/
theorem mem_A {f : F[X]} (hdeg : f.natDegree = 3) {P : ℕ} {u : CFunc f}
    (h : CFunc.poleOrder u ≤ P) :
    u.A ∈ Polynomial.degreeLT F (P / 2 + 1) := by
  rw [Polynomial.mem_degreeLT]
  by_cases hA : u.A = 0
  · rw [hA, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · exact (Polynomial.natDegree_lt_iff_degree_lt hA).mp (by
      have h2 := CFunc.two_mul_natDegree_le_poleOrder hdeg u
      omega)

/-- 极点阶不超过 `P` 时 `B` 分量落在 `degreeLT`。 -/
theorem mem_B {f : F[X]} (hdeg : f.natDegree = 3) {P : ℕ} {u : CFunc f}
    (h : CFunc.poleOrder u ≤ P) :
    u.B ∈ Polynomial.degreeLT F ((P - 3) / 2 + 1) := by
  rw [Polynomial.mem_degreeLT]
  by_cases hB : u.B = 0
  · rw [hB, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · exact (Polynomial.natDegree_lt_iff_degree_lt hB).mp (by
      have h2 := CFunc.natDegree_B_add_three_le_poleOrder hdeg hB
      have h3 : u.B.natDegree ≤ (P - 3) / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
        omega
      omega)

/-- 从仿射函数读取低次部分。 -/
noncomputable def ofCFunc {f : F[X]} (hdeg : f.natDegree = 3) (P : ℕ) (u : CFunc f)
    (h : CFunc.poleOrder u ≤ P) : Param F P :=
  (⟨u.A, mem_A hdeg h⟩, ⟨u.B, mem_B hdeg h⟩)

/-- 低次部分重构原函数。 -/
theorem toCFunc_ofCFunc {f : F[X]} (hdeg : f.natDegree = 3) (P : ℕ) (u : CFunc f)
    (h : CFunc.poleOrder u ≤ P) :
    (ofCFunc hdeg P u h).toCFunc f = u := rfl

/-- `toCFunc` 是单射。 -/
theorem toCFunc_injective (f : F[X]) :
    Function.Injective (toCFunc (F := F) (t := t) f) := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  have h1 : (a1 : F[X]) = (b1 : F[X]) := congrArg CFunc.A h
  have h2 : (a2 : F[X]) = (b2 : F[X]) := congrArg CFunc.B h
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- 参数对应的仿射函数极点阶不超过 `t`（`t ≥ 3`）。 -/
theorem poleOrder_toCFunc_le {f : F[X]} (hdeg : f.natDegree = 3) (ht : 3 ≤ t)
    (b : Param F t) :
    CFunc.poleOrder (b.toCFunc f) ≤ t := by
  refine CFunc.poleOrder_le_of_deg_le hdeg ?_ ?_
  · show 2 * (b.1 : F[X]).natDegree ≤ t
    have hb : (b.1 : F[X]).natDegree < t / 2 + 1 := by
      by_cases h0 : (b.1 : F[X]) = 0
      · rw [h0, natDegree_zero]
        omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (Polynomial.mem_degreeLT.mp b.1.2)
    have h2 : 2 * (t / 2) ≤ t := Nat.mul_div_le t 2
    omega
  · show 2 * (b.2 : F[X]).natDegree + 3 ≤ t
    have hb : (b.2 : F[X]).natDegree < (t - 3) / 2 + 1 := by
      by_cases h0 : (b.2 : F[X]) = 0
      · rw [h0, natDegree_zero]
        omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (Polynomial.mem_degreeLT.mp b.2.2)
    have h2 : 2 * ((t - 3) / 2) ≤ t - 3 := Nat.mul_div_le (t - 3) 2
    omega

/-- 参数空间的基数：`#(Param t) = q^t`（`t ≥ 3`）。 -/
theorem card_param (ht : 3 ≤ t) :
    Fintype.card (Param F t) = Fintype.card F ^ t := by
  have hdim : t / 2 + 1 + ((t - 3) / 2 + 1) = t := by omega
  change Fintype.card (Polynomial.degreeLT F (t / 2 + 1)
      × Polynomial.degreeLT F ((t - 3) / 2 + 1)) = Fintype.card F ^ t
  rw [Fintype.card_prod, card_degreeLT, card_degreeLT, ← pow_add, hdim]

end Param

/-! ## 辅助函数 `W` 与线性系统 `δ` -/

section Construction

variable {f : F[X]}
variable (p μ : ℕ) [Fact p.Prime] [CharP F p]

namespace CFunc

/-- 单项式的极点阶不超过 `i+1`。 -/
theorem poleOrder_smono_le (hdeg : f.natDegree = 3) (i : ℕ) :
    poleOrder (smono (f := f) i) ≤ i + 1 := by
  by_cases hi : i = 0
  · subst hi
    rw [poleOrder_smono_zero]
    omega
  · rw [poleOrder_smono hdeg (by omega)]

/-- `W = Σ c_i s_i^{p^μ}`。 -/
noncomputable def Wof (m : ℕ) (c : Fin m → CFunc f) : CFunc f :=
  ∑ i : Fin m, mul (c i) (powFrob p μ (smono (f := f) i))

/-- `δ(b) = Σ b_i^{p^μ} s_i`。 -/
noncomputable def delta (n m : ℕ) (b : Fin m → Param F n) : CFunc f :=
  ∑ i : Fin m, mul (powFrob p μ ((b i).toCFunc f)) (smono (f := f) i)

/-- `W` 的极点阶上界。 -/
theorem poleOrder_Wof_le (hp2 : p ≠ 2) (hdeg : f.natDegree = 3) {n m : ℕ}
    {c : Fin m → CFunc f} (hc : ∀ i, poleOrder (c i) ≤ n) :
    poleOrder (Wof p μ m c) ≤ n + p ^ μ * m := by
  classical
  refine poleOrder_sum_le_of_forall_le hdeg Finset.univ _ (M := n + p ^ μ * m) ?_
  intro i _
  refine (poleOrder_mul_le (c i) (powFrob p μ (smono (f := f) i))).trans ?_
  have h1 : poleOrder (powFrob p μ (smono (f := f) i))
      ≤ p ^ μ * poleOrder (smono (f := f) i) :=
    poleOrder_powFrob_le (p := p) hp2 μ _
  have h2 : poleOrder (smono (f := f) i) ≤ (i : ℕ) + 1 := poleOrder_smono_le hdeg i
  have h3 : (i : ℕ) + 1 ≤ m := by
    have := i.isLt
    omega
  have h4 : p ^ μ * poleOrder (smono (f := f) i) ≤ p ^ μ * m :=
    Nat.mul_le_mul_left _ (h2.trans h3)
  have h5 := hc i
  omega

/-- `δ(b)` 的极点阶上界。 -/
theorem poleOrder_delta_le (hp2 : p ≠ 2) (hdeg : f.natDegree = 3) {n m : ℕ}
    {b : Fin m → Param F n} (hb : ∀ i, poleOrder ((b i).toCFunc f) ≤ n) :
    poleOrder (delta (f := f) p μ n m b) ≤ p ^ μ * n + m := by
  classical
  refine poleOrder_sum_le_of_forall_le hdeg Finset.univ _ (M := p ^ μ * n + m) ?_
  intro i _
  refine (poleOrder_mul_le (powFrob p μ ((b i).toCFunc f))
    (smono (f := f) i)).trans ?_
  have h1 : poleOrder (powFrob p μ ((b i).toCFunc f))
      ≤ p ^ μ * poleOrder ((b i).toCFunc f) :=
    poleOrder_powFrob_le (p := p) hp2 μ _
  have h2 : poleOrder (smono (f := f) i) ≤ (i : ℕ) + 1 := poleOrder_smono_le hdeg i
  have h3 : (i : ℕ) + 1 ≤ m := by
    have := i.isLt
    omega
  have h4 : p ^ μ * poleOrder ((b i).toCFunc f) ≤ p ^ μ * n :=
    Nat.mul_le_mul_left _ (hb i)
  omega

end CFunc

/-- 曲线 `y² = f(x)` 的仿射 `F_q`-点数。 -/
noncomputable def affCount (f : F[X]) : ℕ :=
  (Finset.univ.filter (fun pt : F × F => pt.2 ^ 2 = f.eval pt.1)).card

namespace CFunc

/-- **辅助函数在曲线点上的消失**：若 `δ(b) = δ(b')`，则
`W = Σ (b_i - b'_i)·s_i^{p^μ}` 在曲线 `y²=f(x)` 的所有 `F_q`-点上取零。 -/
theorem eval_Wof_cOf_eq_zero (hp2 : p ≠ 2) (hdeg : f.natDegree = 3)
    (hcard : Fintype.card F = p ^ (2 * μ)) {n m : ℕ}
    {b b' : Fin m → Param F n}
    (hδ : delta (f := f) p μ n m b = delta (f := f) p μ n m b')
    {x y : F} (hy : y ^ 2 = f.eval x) :
    eval (Wof p μ m (fun i => (b i).toCFunc f - (b' i).toCFunc f)) x y = 0 := by
  classical
  set c : Fin m → CFunc f := fun i => (b i).toCFunc f - (b' i).toCFunc f with hc
  have hWeval : eval (Wof p μ m c) x y
      = ∑ i : Fin m, eval (mul (c i) (powFrob p μ (smono (f := f) i))) x y := by
    unfold Wof
    exact eval_sum _ _ x y
  have hterm : ∀ i : Fin m,
      (eval (mul (c i) (powFrob p μ (smono (f := f) i))) x y) ^ (p ^ μ)
        = (eval (c i) x y) ^ (p ^ μ) * eval (smono (f := f) i) x y := by
    intro i
    rw [eval_mul hy, mul_pow, eval_powFrob (p := p) hp2 μ _ hy, ← pow_mul]
    have hexp : p ^ μ * p ^ μ = p ^ (2 * μ) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hexp, ← hcard, FiniteField.pow_card]
  have hpow : (eval (Wof p μ m c) x y) ^ (p ^ μ) = 0 := by
    rw [hWeval, sum_pow_char_pow]
    simp_rw [hterm]
    have hb : eval (delta (f := f) p μ n m b) x y
        = ∑ i : Fin m, (eval ((b i).toCFunc f) x y) ^ (p ^ μ)
            * eval (smono (f := f) i) x y := by
      unfold delta
      rw [eval_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_mul hy, eval_powFrob (p := p) hp2 μ _ hy]
    have hb' : eval (delta (f := f) p μ n m b') x y
        = ∑ i : Fin m, (eval ((b' i).toCFunc f) x y) ^ (p ^ μ)
            * eval (smono (f := f) i) x y := by
      unfold delta
      rw [eval_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_mul hy, eval_powFrob (p := p) hp2 μ _ hy]
    trans (eval (delta (f := f) p μ n m b) x y
        - eval (delta (f := f) p μ n m b') x y)
    · rw [hb, hb', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc]
      simp only
      rw [eval_sub', sub_pow_char_pow]
      ring
    · rw [hδ, sub_self]
  have hpne : p ^ μ ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  exact (pow_eq_zero_iff hpne).mp hpow

/-- **辅助函数非零**：`c_i = b_i - b'_i`，`b ≠ b'`，且各项极点阶不超过 `n < p^μ`，
则 `W = Σ c_i s_i^{p^μ}` 非零（由最高指标项严格支配）。 -/
theorem Wof_cOf_ne_zero (hp2 : p ≠ 2) (hdeg : f.natDegree = 3) {n m : ℕ}
    (hn3 : 3 ≤ n) (hn : n < p ^ μ)
    {b b' : Fin m → Param F n} (hne : b ≠ b') :
    Wof p μ m (fun i => (b i).toCFunc f - (b' i).toCFunc f) ≠ 0 := by
  classical
  set c : Fin m → CFunc f := fun i => (b i).toCFunc f - (b' i).toCFunc f with hc
  have hc_ne : ∃ i, c i ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hne
    funext i
    have hz : (b i).toCFunc f = (b' i).toCFunc f := sub_eq_zero.mp (hall i)
    exact Param.toCFunc_injective (F := F) (t := n) f hz
  have hc_bound : ∀ i, poleOrder (c i) ≤ n := by
    intro i
    have h1 : poleOrder ((b i).toCFunc f) ≤ n :=
      Param.poleOrder_toCFunc_le (F := F) (t := n) hdeg hn3 (b i)
    have h2 : poleOrder (-((b' i).toCFunc f)) ≤ n := by
      rw [poleOrder_neg]
      exact Param.poleOrder_toCFunc_le (F := F) (t := n) hdeg hn3 (b' i)
    have hsub : c i = (b i).toCFunc f + (-((b' i).toCFunc f)) := by
      simp [hc, sub_eq_add_neg]
    rw [hsub]
    exact (poleOrder_add_le hdeg _ _).trans (max_le h1 h2)
  set S := Finset.univ.filter (fun i : Fin m => c i ≠ 0) with hS
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hc_ne
    exact ⟨i, by simp [hS, hi]⟩
  set i₀ := S.max' hSne with hi₀
  have hi₀S : i₀ ∈ S := Finset.max'_mem S hSne
  have hle : ∀ i ∈ S, i ≤ i₀ := fun i hi => Finset.le_max' S i hi
  have hc0 : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  have hW_subset : Wof p μ m c
      = ∑ i ∈ S, mul (c i) (powFrob p μ (smono (f := f) i)) := by
    rw [Wof, ← Finset.sum_subset
      (Finset.filter_subset (fun i => c i ≠ 0) (Finset.univ : Finset (Fin m))) ?_]
    intro i _ hi
    have hci : c i = 0 := by
      by_contra h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    rw [hci, mul_zero']
  have hc_norm : normPoly (c i₀) ≠ 0 := by
    intro h0
    obtain ⟨hA, hB⟩ := (normPoly_eq_zero_iff hdeg (c i₀)).mp h0
    exact hc0 (ext hA hB)
  have hpow_norm : normPoly (powFrob p μ (smono (f := f) i₀)) ≠ 0 := by
    rw [normPoly_powFrob (p := p) hp2]
    exact pow_ne_zero _ (normPoly_smono_ne_zero' hdeg i₀)
  have htop_ne : normPoly (mul (c i₀) (powFrob p μ (smono (f := f) i₀))) ≠ 0 := by
    rw [normPoly_mul]
    exact mul_ne_zero hc_norm hpow_norm
  by_cases hi₀0 : (i₀ : ℕ) = 0
  · -- `i₀ = 0`：`S` 只能是单点
    have hsingle : S = {i₀} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨hi₀S, ?_⟩
      intro i hiS
      by_contra hii
      have hlt : i < i₀ := lt_of_le_of_ne (hle i hiS) hii
      have hlt' : (i : ℕ) < (i₀ : ℕ) := hlt
      rw [hi₀0] at hlt'
      omega
    rw [hW_subset, hsingle, Finset.sum_singleton]
    intro hzero
    apply htop_ne
    rw [hzero]
    simp [normPoly]
  · -- `i₀ ≥ 1`
    have hi0pos : 1 ≤ (i₀ : ℕ) := by omega
    have hsp : poleOrder (smono (f := f) i₀) = (i₀ : ℕ) + 1 :=
      poleOrder_smono hdeg hi0pos
    have htop_eq : poleOrder (mul (c i₀) (powFrob p μ (smono (f := f) i₀)))
        = poleOrder (c i₀) + p ^ μ * ((i₀ : ℕ) + 1) := by
      rw [poleOrder_mul_eq hc_norm hpow_norm,
        poleOrder_powFrob_eq (p := p) hp2 (normPoly_smono_ne_zero' hdeg i₀), hsp]
    have hdom : ∀ i ∈ S, i ≠ i₀ →
        poleOrder (mul (c i) (powFrob p μ (smono (f := f) i)))
          < poleOrder (mul (c i₀) (powFrob p μ (smono (f := f) i₀))) := by
      intro i hiS hii
      have hlt : i < i₀ := lt_of_le_of_ne (hle i hiS) hii
      have hup : poleOrder (mul (c i) (powFrob p μ (smono (f := f) i)))
          ≤ n + p ^ μ * (i₀ : ℕ) := by
        refine (poleOrder_mul_le (c i) (powFrob p μ (smono (f := f) i))).trans ?_
        have h1 : poleOrder (powFrob p μ (smono (f := f) i))
            ≤ p ^ μ * poleOrder (smono (f := f) i) :=
          poleOrder_powFrob_le (p := p) hp2 μ _
        have h2 : poleOrder (smono (f := f) i) ≤ (i : ℕ) + 1 := poleOrder_smono_le hdeg i
        have h3 : p ^ μ * poleOrder (smono (f := f) i) ≤ p ^ μ * ((i : ℕ) + 1) :=
          Nat.mul_le_mul_left _ h2
        have h4 : p ^ μ * ((i : ℕ) + 1) ≤ p ^ μ * (i₀ : ℕ) :=
          Nat.mul_le_mul_left _ (by omega)
        have h5 := hc_bound i
        omega
      have htop_ge : p ^ μ * ((i₀ : ℕ) + 1)
          ≤ poleOrder (mul (c i₀) (powFrob p μ (smono (f := f) i₀))) := by
        rw [htop_eq]
        omega
      have hmid : n + p ^ μ * (i₀ : ℕ) < p ^ μ * ((i₀ : ℕ) + 1) := by
        have h8 : p ^ μ * ((i₀ : ℕ) + 1) = p ^ μ * (i₀ : ℕ) + p ^ μ := by ring
        omega
      omega
    have hWdominant : poleOrder (∑ i ∈ S, mul (c i) (powFrob p μ (smono (f := f) i)))
        = poleOrder (mul (c i₀) (powFrob p μ (smono (f := f) i₀))) :=
      poleOrder_sum_eq_of_dominant hdeg S _ hi₀S htop_ne hdom
    have hWpole : poleOrder (Wof p μ m c)
        = poleOrder (mul (c i₀) (powFrob p μ (smono (f := f) i₀))) := by
      rw [hW_subset]
      exact hWdominant
    have hpos : 0 < poleOrder (mul (c i₀) (powFrob p μ (smono (f := f) i₀))) := by
      rw [htop_eq]
      have hp_pos : 0 < p ^ μ := pow_pos (Fact.out : p.Prime).pos μ
      nlinarith
    intro hzero
    rw [hzero, poleOrder_zero] at hWpole
    omega

/-- **Bombieri 辅助函数存在性**：`q = p^(2μ) ≥ 25` 时存在非零 `W`，极点阶
`≤ q + 3e`（`e = p^μ`），且在曲线 `y²=f(x)` 的全部 `F_q`-点上消失。 -/
theorem exists_auxiliary (hp2 : p ≠ 2) {f : F[X]} (hdeg : f.natDegree = 3)
    (hcard : Fintype.card F = p ^ (2 * μ)) (he : 5 ≤ p ^ μ) :
    ∃ W : CFunc f, W ≠ 0 ∧ poleOrder W ≤ (p ^ μ) ^ 2 + 3 * p ^ μ ∧
      ∀ x y : F, y ^ 2 = f.eval x → eval W x y = 0 := by
  classical
  set n := p ^ μ - 1 with hn
  set m := p ^ μ + 2 with hm
  set P := p ^ μ * n + m with hP
  have hn3 : 3 ≤ n := by omega
  have hn_lt : n < p ^ μ := by omega
  have hnm : P < n * m := by
    have h4 : 4 ≤ n := by omega
    have hm3 : m = n + 3 := by omega
    have he1 : p ^ μ = n + 1 := by omega
    rw [hP, he1, hm3]
    nlinarith
  have hq1 : 1 < Fintype.card F := by
    rw [hcard]
    have hp1 : 1 < p := by
      have := (Fact.out : p.Prime).two_le
      omega
    have hμ : 0 < μ := by
      by_contra h
      have h0 : μ = 0 := by omega
      rw [h0] at he
      simp at he
    exact Nat.one_lt_pow (by omega) hp1
  have hcard_dom : Fintype.card (Fin m → Param F n) = Fintype.card F ^ (n * m) := by
    rw [Fintype.card_fun, Param.card_param hn3, ← pow_mul]
    simp
  have hcard_cod : Fintype.card (Param F P) = Fintype.card F ^ P :=
    Param.card_param (by omega)
  have hcard_lt : Fintype.card (Param F P) < Fintype.card (Fin m → Param F n) := by
    rw [hcard_dom, hcard_cod]
    exact Nat.pow_lt_pow_right hq1 hnm
  have hle : ∀ b : Fin m → Param F n, poleOrder (delta (f := f) p μ n m b) ≤ P := by
    intro b
    rw [hP]
    exact poleOrder_delta_le (p := p) (μ := μ) hp2 hdeg
      (fun i => Param.poleOrder_toCFunc_le (F := F) (t := n) hdeg hn3 (b i))
  obtain ⟨b, b', hne, henc⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun b : Fin m → Param F n =>
      Param.ofCFunc hdeg P (delta (f := f) p μ n m b) (hle b)) hcard_lt
  have hδ : delta (f := f) p μ n m b = delta (f := f) p μ n m b' := by
    calc delta (f := f) p μ n m b
        = (Param.ofCFunc hdeg P (delta (f := f) p μ n m b) (hle b)).toCFunc f :=
          (Param.toCFunc_ofCFunc hdeg P _ (hle b)).symm
      _ = (Param.ofCFunc hdeg P (delta (f := f) p μ n m b') (hle b')).toCFunc f := by
          rw [henc]
      _ = delta (f := f) p μ n m b' := Param.toCFunc_ofCFunc hdeg P _ (hle b')
  refine ⟨Wof p μ m (fun i => (b i).toCFunc f - (b' i).toCFunc f), ?_, ?_, ?_⟩
  · exact Wof_cOf_ne_zero (p := p) (μ := μ) hp2 hdeg hn3 hn_lt hne
  · have hb : ∀ i, poleOrder ((b i).toCFunc f - (b' i).toCFunc f) ≤ n := by
      intro i
      have h1 : poleOrder ((b i).toCFunc f) ≤ n :=
        Param.poleOrder_toCFunc_le (F := F) (t := n) hdeg hn3 (b i)
      have h2 : poleOrder (-((b' i).toCFunc f)) ≤ n := by
        rw [poleOrder_neg]
        exact Param.poleOrder_toCFunc_le (F := F) (t := n) hdeg hn3 (b' i)
      have hsub : (b i).toCFunc f - (b' i).toCFunc f
          = (b i).toCFunc f + (-((b' i).toCFunc f)) := by
        rw [sub_eq_add_neg]
      rw [hsub]
      exact (poleOrder_add_le hdeg _ _).trans (max_le h1 h2)
    have hbound := poleOrder_Wof_le (p := p) (μ := μ) hp2 hdeg hb
    have harith : n + p ^ μ * m ≤ (p ^ μ) ^ 2 + 3 * p ^ μ := by
      have hm3 : m = n + 3 := by omega
      have he1 : p ^ μ = n + 1 := by omega
      have h4 : 4 ≤ n := by omega
      rw [hm3, he1]
      nlinarith
    exact hbound.trans harith
  · intro x y hy
    exact eval_Wof_cOf_eq_zero (p := p) (μ := μ) hp2 hdeg hcard hδ hy

/-- **仿射点数上界**：`N_aff ≤ q + 3e`（`q = p^(2μ)`，`e = p^μ ≥ 5`）。 -/
theorem affCount_le_of_aux {f : F[X]} (hp2 : p ≠ 2) (hdeg : f.natDegree = 3)
    (hcard : Fintype.card F = p ^ (2 * μ)) (he : 5 ≤ p ^ μ) :
    affCount f ≤ Fintype.card F + 3 * p ^ μ := by
  classical
  obtain ⟨W, hWne, hpole, hvan⟩ :=
    exists_auxiliary (p := p) (μ := μ) (f := f) hp2 hdeg hcard he
  have hnorm : normPoly W ≠ 0 := by
    intro h0
    apply hWne
    obtain ⟨hA, hB⟩ := (normPoly_eq_zero_iff hdeg W).mp h0
    exact ext hA hB
  have hsplit : affCount f
      = ∑ x : F, (Finset.univ.filter (fun y : F => y ^ 2 = f.eval x)).card := by
    unfold affCount
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ =>
      (Finset.card_filter (s := (Finset.univ : Finset F))
        (p := fun y : F => y ^ 2 = f.eval x)).symm
  have hle : affCount f ≤ vanishCount W := by
    rw [hsplit]
    unfold vanishCount
    refine Finset.sum_le_sum fun x _ => Finset.card_le_card ?_
    intro y hy
    simp only [fiberZeros, Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, hy.2, hvan x y hy.2⟩
  have hle2 : vanishCount W ≤ poleOrder W := vanishCount_le_natDegree hdeg hnorm
  have hpole' : poleOrder W ≤ Fintype.card F + 3 * p ^ μ := by
    rw [hcard, show 2 * μ = μ * 2 from by ring, pow_mul]
    exact hpole
  exact hle.trans (hle2.trans hpole')

/-- **仿射点数上界（实形式）**：`N_aff ≤ q + 3√q`。 -/
theorem affCount_le_sqrt {f : F[X]} (hp2 : p ≠ 2) (hdeg : f.natDegree = 3)
    (hcard : Fintype.card F = p ^ (2 * μ)) (he : 5 ≤ p ^ μ) :
    (affCount f : ℝ) ≤ (Fintype.card F : ℝ) + 3 * Real.sqrt (Fintype.card F : ℝ) := by
  have h := affCount_le_of_aux (p := p) (μ := μ) hp2 hdeg hcard he
  have hsqrt : Real.sqrt (Fintype.card F : ℝ) = (p ^ μ : ℝ) := by
    have hsq : ((p ^ μ : ℕ) : ℝ) ^ 2 = (Fintype.card F : ℝ) := by
      rw [hcard, show 2 * μ = μ * 2 from by ring, pow_mul]
      push_cast
      ring
    rw [← hsq, Real.sqrt_sq (by positivity), Nat.cast_pow]
  have hcast : (affCount f : ℝ) ≤ (Fintype.card F : ℝ) + 3 * (p ^ μ : ℝ) := by
    exact_mod_cast h
  rw [hsqrt]
  exact hcast

/-- **仿射点数的双侧界**（二次扭曲）：`|N_aff − q| ≤ 3√q`。 -/
theorem affCount_abs_le_sqrt {f : F[X]} (hp2 : p ≠ 2) (hdeg : f.natDegree = 3)
    (hcard : Fintype.card F = p ^ (2 * μ)) (he : 5 ≤ p ^ μ) :
    |(affCount f : ℝ) - (Fintype.card F : ℝ)|
      ≤ 3 * Real.sqrt (Fintype.card F : ℝ) := by
  classical
  have hk : ringChar F ≠ 2 := by
    rw [ringChar.eq (R := F) p]
    exact hp2
  obtain ⟨d, hd⟩ := quadraticChar_exists_neg_one (F := F) hk
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, quadraticChar_zero] at hd
    norm_num at hd
  set g : F[X] := C d * f with hg
  have hCd : (C d : F[X]) ≠ 0 := by
    rw [Polynomial.C_ne_zero]
    exact hd0
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hgdeg : g.natDegree = 3 := by
    rw [hg, Polynomial.natDegree_mul hCd hf0, Polynomial.natDegree_C, hdeg]
  have hupf := affCount_le_sqrt (p := p) (μ := μ) hp2 hdeg hcard he
  have hupg := affCount_le_sqrt (p := p) (μ := μ) hp2 hgdeg hcard he
  have hcf : (affCount f : ℤ) = Fintype.card F + ∑ x : F, quadraticChar F (f.eval x) := by
    have := card_pts_eq (K := F) hk (fun x : F => f.eval x)
    simpa [affCount] using this
  have hcg : (affCount g : ℤ) = Fintype.card F + ∑ x : F, quadraticChar F (g.eval x) := by
    have := card_pts_eq (K := F) hk (fun x : F => g.eval x)
    simpa [affCount] using this
  have hsum : (∑ x : F, quadraticChar F (g.eval x))
      = quadraticChar F d * ∑ x : F, quadraticChar F (f.eval x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hg]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    exact (quadraticChar F).map_mul d (f.eval x)
  have hrelZ : (affCount g : ℤ) - Fintype.card F
      = -((affCount f : ℤ) - Fintype.card F) := by
    rw [hcf, hcg, hsum, hd]
    ring
  have hrel : (affCount g : ℝ) - (Fintype.card F : ℝ)
      = -((affCount f : ℝ) - (Fintype.card F : ℝ)) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hrelZ
    push_cast at h
    linarith
  have h1 : (affCount f : ℝ) - (Fintype.card F : ℝ)
      ≤ 3 * Real.sqrt (Fintype.card F : ℝ) := by linarith
  have h2 : -((affCount f : ℝ) - (Fintype.card F : ℝ))
      ≤ 3 * Real.sqrt (Fintype.card F : ℝ) := by
    rw [← hrel]
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

end CFunc

end Construction

end FormalDerivativeRiemann
