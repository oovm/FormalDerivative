import FormalDerivativeRiemann.BombieriAux
import FormalDerivativeRiemann.HyperellipticDegree

set_option maxHeartbeats 4000000
set_option autoImplicit false

/-!
# 超椭圆曲线的 Bombieri 构造（任意亏格）

设 `d = 2g+1`（奇数），曲线 `y² = f(x)`、`deg f = d`。本文件把
`BombieriAux` 的 genus 1 构造推广到任意亏格：

* `ParamG d t`：极点阶 `≤ t` 的参数空间 `A + yB`，基数 `q^{t-g+1}`
  （Riemann–Roch 维数）；
* `smonoG g i`：按极点阶递增排列的单项式 `1, x, x², …, y, xy, …`，
  极点阶 `min (2i) (i+g)`；
* `deltaG`、`WofG`：`δ(b)=Σ b_i^{p^μ} s_i`、`W=Σ c_i s_i^{p^μ}` 的显式版本；
* `poleOrder_deltaG_le`、`poleOrder_WofG_le`：极点阶预算；
* `eval_WofG_eq_zero`：`W(P)^{p^μ}=δ(b-b')(P)=0` 于全部 `F_q`-点；
* `WofG_ne_zero`：`n < p^μ` 时最高极点项严格支配，故 `W≠0`；
* `exists_auxiliary_gen`：维数比较 `m(n-g+1) > en+(m+g-1)` 给出非零辅助函数，
  其极点阶 `≤ q+(3g+2)√q`（`e=p^μ`、`n=e-1`、`m=e+2g+2`）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

universe u

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## 参数空间 -/

/-- 极点阶 `≤ t` 的参数空间：`A` 次数 `< t/2+1`，`B` 次数 `< (t-d)/2+1`。 -/
abbrev ParamG (F : Type u) [Semiring F] (d t : ℕ) : Type u :=
  Polynomial.degreeLT F (t / 2 + 1) × Polynomial.degreeLT F ((t - d) / 2 + 1)

namespace ParamG

variable {d t : ℕ}

/-- `ParamG` 的有限性（经 `degreeLT` 的线性等价）。 -/
noncomputable instance : Fintype (ParamG F d t) := by
  unfold ParamG
  infer_instance

/-- 参数空间的基数：`#ParamG d t = q^{t-g+1}`（`d=2g+1 ≤ t`）。 -/
theorem card_paramG {g : ℕ} (hd : d = 2 * g + 1) (ht : d ≤ t) :
    Fintype.card (ParamG F d t) = Fintype.card F ^ (t - g + 1) := by
  have hdim : t / 2 + 1 + ((t - d) / 2 + 1) = t - g + 1 := by
    subst hd
    omega
  change Fintype.card (Polynomial.degreeLT F (t / 2 + 1)
      × Polynomial.degreeLT F ((t - d) / 2 + 1)) = _
  rw [Fintype.card_prod, FormalDerivativeRiemann.Param.card_degreeLT,
    FormalDerivativeRiemann.Param.card_degreeLT, ← pow_add, hdim]

/-- 参数对应的仿射函数 `A + yB`。 -/
noncomputable def toCFunc (f : F[X]) (b : ParamG F d t) : CFunc f :=
  ⟨(b.1 : F[X]), (b.2 : F[X])⟩

/-- `toCFunc` 是单射。 -/
theorem toCFunc_injective (f : F[X]) :
    Function.Injective (toCFunc (F := F) (d := d) (t := t) f) := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  have h1 : (a1 : F[X]) = (b1 : F[X]) := congrArg CFunc.A h
  have h2 : (a2 : F[X]) = (b2 : F[X]) := congrArg CFunc.B h
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- 极点阶 `≤ P` 时 `A` 分量落在 `degreeLT (P/2+1)`。 -/
theorem mem_A {f : F[X]} (hdeg : f.natDegree = d) (hodd : Odd d) {P : ℕ}
    {u : CFunc f} (h : CFunc.poleOrder u ≤ P) :
    u.A ∈ Polynomial.degreeLT F (P / 2 + 1) := by
  rw [Polynomial.mem_degreeLT]
  by_cases hA : u.A = 0
  · rw [hA, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · refine (Polynomial.natDegree_lt_iff_degree_lt hA).mp ?_
    have h2 := CFunc.two_mul_natDegree_le_poleOrder_gen hdeg hodd u
    omega

/-- 极点阶 `≤ P`（`d ≤ P`）时 `B` 分量落在 `degreeLT ((P-d)/2+1)`。 -/
theorem mem_B {f : F[X]} (hdeg : f.natDegree = d) (hodd : Odd d) {P : ℕ}
    (hP : d ≤ P) {u : CFunc f} (h : CFunc.poleOrder u ≤ P) :
    u.B ∈ Polynomial.degreeLT F ((P - d) / 2 + 1) := by
  rw [Polynomial.mem_degreeLT]
  by_cases hB : u.B = 0
  · rw [hB, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · refine (Polynomial.natDegree_lt_iff_degree_lt hB).mp ?_
    have h2 := CFunc.natDegree_B_add_le_poleOrder_gen hdeg hodd hB
    have h3 : 2 * u.B.natDegree ≤ P - d := by omega
    have h4 : u.B.natDegree ≤ (P - d) / 2 :=
      (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by omega)
    omega

/-- 从极点阶 `≤ P` 的函数读取参数。 -/
noncomputable def ofCFunc {f : F[X]} (hdeg : f.natDegree = d) (hodd : Odd d) (P : ℕ)
    (hP : d ≤ P) (u : CFunc f) (h : CFunc.poleOrder u ≤ P) : ParamG F d P :=
  (⟨u.A, mem_A hdeg hodd h⟩, ⟨u.B, mem_B hdeg hodd hP h⟩)

/-- 低次部分重构原函数。 -/
theorem toCFunc_ofCFunc {f : F[X]} (hdeg : f.natDegree = d) (hodd : Odd d) (P : ℕ)
    (hP : d ≤ P) (u : CFunc f) (h : CFunc.poleOrder u ≤ P) :
    (ofCFunc hdeg hodd P hP u h).toCFunc f = u := rfl

/-- 参数对应的仿射函数极点阶不超过 `t`（`d ≤ t`）。 -/
theorem poleOrder_toCFunc_le {f : F[X]} (hdeg : f.natDegree = d) (hodd : Odd d)
    (ht : d ≤ t) (b : ParamG F d t) :
    CFunc.poleOrder (b.toCFunc f) ≤ t := by
  refine CFunc.poleOrder_le_of_deg_le_gen hdeg ?_ ?_
  · show 2 * (b.1 : F[X]).natDegree ≤ t
    have hb : (b.1 : F[X]).natDegree < t / 2 + 1 := by
      by_cases h0 : (b.1 : F[X]) = 0
      · rw [h0, natDegree_zero]
        omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (Polynomial.mem_degreeLT.mp b.1.2)
    omega
  · show 2 * (b.2 : F[X]).natDegree + d ≤ t
    have hb : (b.2 : F[X]).natDegree < (t - d) / 2 + 1 := by
      by_cases h0 : (b.2 : F[X]) = 0
      · rw [h0, natDegree_zero]
        omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (Polynomial.mem_degreeLT.mp b.2.2)
    omega

end ParamG

/-! ## 单项式序列 `1, x, x², …, y, xy, …`（按极点阶递增） -/

/-- 第 `i` 个单项式：前 `g+1` 个是 `x^i`，之后按 `y x^k` 与 `x^k` 交替。
极点阶为 `min (2i) (i+g)`（`d = 2g+1`）。 -/
noncomputable def smonoG (f : F[X]) (g : ℕ) (i : ℕ) : CFunc f :=
  if i ≤ g then ⟨X ^ i, 0⟩
  else if (i - g) % 2 = 1 then ⟨0, X ^ ((i - g - 1) / 2)⟩
  else ⟨X ^ ((i + g) / 2), 0⟩

namespace CFunc

variable {f : F[X]} {d g : ℕ}

/-- `x^m` 的范数是 `x^{2m}`。 -/
theorem normPoly_xpow (m : ℕ) :
    normPoly (⟨X ^ m, 0⟩ : CFunc f) = X ^ (2 * m) := by
  rw [normPoly]
  simp only [pow_two, mul_zero, sub_zero]
  rw [← pow_two, ← pow_mul]
  congr 1
  ring

/-- `x^m` 的极点阶是 `2m`。 -/
theorem poleOrder_xpow (m : ℕ) :
    poleOrder (⟨X ^ m, 0⟩ : CFunc f) = 2 * m := by
  rw [poleOrder, normPoly_xpow, natDegree_X_pow]

/-- `y·x^k` 的范数是 `-(f·(x^k)²)`。 -/
theorem normPoly_yxpow (k : ℕ) :
    normPoly (⟨0, X ^ k⟩ : CFunc f) = -(f * (X ^ k) ^ 2) := by
  rw [normPoly]
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero]
  ring

/-- `y·x^k` 的极点阶是 `d + 2k`（`d = deg f ≥ 1`）。 -/
theorem poleOrder_yxpow (hdeg : f.natDegree = d) (hd : 1 ≤ d) (k : ℕ) :
    poleOrder (⟨0, X ^ k⟩ : CFunc f) = d + 2 * k := by
  have hf : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hdeg
    omega
  rw [poleOrder, normPoly_yxpow, natDegree_neg,
    natDegree_f_mul_sq_gen hdeg hf (pow_ne_zero k X_ne_zero), natDegree_X_pow]

/-- `smonoG` 的极点阶：`min (2i) (i+g)`。 -/
theorem poleOrder_smonoG (hdeg : f.natDegree = d) (hd : d = 2 * g + 1) (i : ℕ) :
    poleOrder (smonoG f g i) = min (2 * i) (i + g) := by
  have hd1 : 1 ≤ d := by omega
  by_cases hi : i ≤ g
  · rw [smonoG, if_pos hi]
    rw [poleOrder_xpow, min_eq_left (by omega)]
  · rw [smonoG, if_neg hi]
    by_cases hpar : (i - g) % 2 = 1
    · rw [if_pos hpar]
      have hk : d + 2 * ((i - g - 1) / 2) = i + g := by
        omega
      rw [poleOrder_yxpow hdeg hd1, hk, min_eq_right (by omega)]
    · rw [if_neg hpar]
      have hpar0 : (i - g) % 2 = 0 := by omega
      have hk : 2 * ((i + g) / 2) = i + g := by omega
      rw [poleOrder_xpow, hk, min_eq_right (by omega)]

/-- 单项式序列的极点阶严格递增。 -/
theorem poleOrder_smonoG_strictMono (hdeg : f.natDegree = d) (hd : d = 2 * g + 1)
    {i j : ℕ} (hij : i < j) :
    poleOrder (smonoG f g i) < poleOrder (smonoG f g j) := by
  rw [poleOrder_smonoG hdeg hd, poleOrder_smonoG hdeg hd]
  omega

end CFunc

/-! ## 辅助函数 `W` 与线性系统 `δ` -/

section Construction

variable {f : F[X]} {d g : ℕ}
variable (p μ : ℕ) [Fact p.Prime] [CharP F p]

/-- `δ(b) = Σ b_i^{p^μ} s_i`。 -/
noncomputable def deltaG (n m : ℕ) (b : Fin m → ParamG F d n) : CFunc f :=
  ∑ i : Fin m,
    CFunc.mul (CFunc.powFrob p μ ((b i).toCFunc f)) (smonoG f g (i : ℕ))

/-- `δ` 的极点阶上界：`≤ p^μ n + (m+g-1)`。 -/
theorem poleOrder_deltaG_le (hp2 : p ≠ 2) (hdeg : f.natDegree = d) (hd : d = 2 * g + 1)
    {n m : ℕ} {b : Fin m → ParamG F d n}
    (hb : ∀ i, CFunc.poleOrder ((b i).toCFunc f) ≤ n) :
    CFunc.poleOrder (deltaG (f := f) (d := d) (g := g) p μ n m b)
      ≤ p ^ μ * n + (m + g - 1) := by
  classical
  refine CFunc.poleOrder_sum_le_of_forall_le_gen hdeg ⟨g, by omega⟩ _ _ ?_
  intro i _
  refine (CFunc.poleOrder_mul_le (CFunc.powFrob p μ ((b i).toCFunc f))
    (smonoG f g (i : ℕ))).trans ?_
  have h1 : CFunc.poleOrder (CFunc.powFrob p μ ((b i).toCFunc f))
      ≤ p ^ μ * CFunc.poleOrder ((b i).toCFunc f) :=
    CFunc.poleOrder_powFrob_le (p := p) hp2 μ _
  have h2 : CFunc.poleOrder (smonoG f g (i : ℕ)) = min (2 * (i : ℕ)) ((i : ℕ) + g) :=
    CFunc.poleOrder_smonoG hdeg hd (i : ℕ)
  have h3 : (i : ℕ) + g ≤ m + g - 1 := by
    have := i.isLt
    omega
  have h4 : min (2 * (i : ℕ)) ((i : ℕ) + g) ≤ m + g - 1 :=
    (min_le_right _ _).trans h3
  have h5 := hb i
  have h6 : p ^ μ * CFunc.poleOrder ((b i).toCFunc f) ≤ p ^ μ * n :=
    Nat.mul_le_mul_left _ h5
  omega

/-- `W = Σ c_i s_i^{p^μ}`。 -/
noncomputable def WofG (m : ℕ) (c : Fin m → CFunc f) : CFunc f :=
  ∑ i : Fin m, CFunc.mul (c i) (CFunc.powFrob p μ (smonoG f g (i : ℕ)))

/-- `W` 的极点阶上界：`≤ n + p^μ (m+g-1)`。 -/
theorem poleOrder_WofG_le (hp2 : p ≠ 2) (hdeg : f.natDegree = d) (hd : d = 2 * g + 1)
    {n m : ℕ} {c : Fin m → CFunc f} (hc : ∀ i, CFunc.poleOrder (c i) ≤ n) :
    CFunc.poleOrder (WofG (f := f) (g := g) p μ m c)
      ≤ n + p ^ μ * (m + g - 1) := by
  classical
  refine CFunc.poleOrder_sum_le_of_forall_le_gen hdeg ⟨g, by omega⟩ _ _ ?_
  intro i _
  refine (CFunc.poleOrder_mul_le (c i)
    (CFunc.powFrob p μ (smonoG f g (i : ℕ)))).trans ?_
  have h1 : CFunc.poleOrder (CFunc.powFrob p μ (smonoG f g (i : ℕ)))
      ≤ p ^ μ * CFunc.poleOrder (smonoG f g (i : ℕ)) :=
    CFunc.poleOrder_powFrob_le (p := p) hp2 μ _
  have h2 : CFunc.poleOrder (smonoG f g (i : ℕ)) = min (2 * (i : ℕ)) ((i : ℕ) + g) :=
    CFunc.poleOrder_smonoG hdeg hd (i : ℕ)
  have h3 : (i : ℕ) + g ≤ m + g - 1 := by
    have := i.isLt
    omega
  have h4 : min (2 * (i : ℕ)) ((i : ℕ) + g) ≤ m + g - 1 :=
    (min_le_right _ _).trans h3
  have h5 := hc i
  have h6 : p ^ μ * CFunc.poleOrder (smonoG f g (i : ℕ)) ≤ p ^ μ * (m + g - 1) := by
    rw [h2]
    exact Nat.mul_le_mul_left _ h4
  omega

/-- `smonoG` 的范数非零。 -/
theorem normPoly_smonoG_ne_zero (hdeg : f.natDegree = d) (hd : d = 2 * g + 1) (i : ℕ) :
    CFunc.normPoly (smonoG f g i) ≠ 0 := by
  have hf : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hdeg
    omega
  by_cases hi : i ≤ g
  · rw [smonoG, if_pos hi, CFunc.normPoly_xpow]
    exact pow_ne_zero _ X_ne_zero
  · rw [smonoG, if_neg hi]
    by_cases hpar : (i - g) % 2 = 1
    · rw [if_pos hpar, CFunc.normPoly_yxpow]
      exact neg_ne_zero.mpr (mul_ne_zero hf (pow_ne_zero 2 (pow_ne_zero _ X_ne_zero)))
    · rw [if_neg hpar, CFunc.normPoly_xpow]
      exact pow_ne_zero _ X_ne_zero

/-- **辅助函数在曲线点上的消失**。 -/
theorem eval_WofG_eq_zero (hp2 : p ≠ 2) (hdeg : f.natDegree = d) (hd : d = 2 * g + 1)
    (hcard : Fintype.card F = p ^ (2 * μ)) {n m : ℕ} {b b' : Fin m → ParamG F d n}
    (hδ : deltaG (f := f) (d := d) (g := g) p μ n m b
      = deltaG (f := f) (d := d) (g := g) p μ n m b')
    {x y : F} (hy : y ^ 2 = f.eval x) :
    CFunc.eval (WofG (f := f) (g := g) p μ m
      (fun i => (b i).toCFunc f - (b' i).toCFunc f)) x y = 0 := by
  classical
  set c : Fin m → CFunc f := fun i => (b i).toCFunc f - (b' i).toCFunc f with hc
  have hWeval : CFunc.eval (WofG (f := f) (g := g) p μ m c) x y
      = ∑ i : Fin m,
          CFunc.eval (CFunc.mul (c i) (CFunc.powFrob p μ (smonoG f g (i : ℕ)))) x y := by
    unfold WofG
    exact CFunc.eval_sum _ _ x y
  have hterm : ∀ i : Fin m,
      (CFunc.eval (CFunc.mul (c i) (CFunc.powFrob p μ (smonoG f g (i : ℕ)))) x y) ^ (p ^ μ)
        = (CFunc.eval (c i) x y) ^ (p ^ μ)
            * CFunc.eval (smonoG f g (i : ℕ)) x y := by
    intro i
    rw [CFunc.eval_mul hy, mul_pow, CFunc.eval_powFrob (p := p) hp2 μ _ hy, ← pow_mul]
    have hexp : p ^ μ * p ^ μ = p ^ (2 * μ) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hexp, ← hcard, FiniteField.pow_card]
  have hpow : (CFunc.eval (WofG (f := f) (g := g) p μ m c) x y) ^ (p ^ μ) = 0 := by
    rw [hWeval, sum_pow_char_pow]
    simp_rw [hterm]
    have hb : CFunc.eval (deltaG (f := f) (d := d) (g := g) p μ n m b) x y
        = ∑ i : Fin m, (CFunc.eval ((b i).toCFunc f) x y) ^ (p ^ μ)
            * CFunc.eval (smonoG f g (i : ℕ)) x y := by
      unfold deltaG
      rw [CFunc.eval_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [CFunc.eval_mul hy, CFunc.eval_powFrob (p := p) hp2 μ _ hy]
    have hb' : CFunc.eval (deltaG (f := f) (d := d) (g := g) p μ n m b') x y
        = ∑ i : Fin m, (CFunc.eval ((b' i).toCFunc f) x y) ^ (p ^ μ)
            * CFunc.eval (smonoG f g (i : ℕ)) x y := by
      unfold deltaG
      rw [CFunc.eval_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [CFunc.eval_mul hy, CFunc.eval_powFrob (p := p) hp2 μ _ hy]
    trans (CFunc.eval (deltaG (f := f) (d := d) (g := g) p μ n m b) x y
        - CFunc.eval (deltaG (f := f) (d := d) (g := g) p μ n m b') x y)
    · rw [hb, hb', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc]
      simp only
      rw [CFunc.eval_sub', sub_pow_char_pow]
      ring
    · rw [hδ, sub_self]
  have hpne : p ^ μ ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  exact (pow_eq_zero_iff hpne).mp hpow

/-- **辅助函数非零**：`n < p^μ` 时最高极点项严格支配。 -/
theorem WofG_ne_zero (hp2 : p ≠ 2) (hdeg : f.natDegree = d) (hd : d = 2 * g + 1)
    {n m : ℕ} (hdn : d ≤ n) (hn : n < p ^ μ) {b b' : Fin m → ParamG F d n} (hne : b ≠ b') :
    WofG (f := f) (g := g) p μ m (fun i => (b i).toCFunc f - (b' i).toCFunc f) ≠ 0 := by
  classical
  set c : Fin m → CFunc f := fun i => (b i).toCFunc f - (b' i).toCFunc f with hc
  have hc_ne : ∃ i, c i ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hne
    funext i
    have hz : (b i).toCFunc f = (b' i).toCFunc f := sub_eq_zero.mp (hall i)
    exact ParamG.toCFunc_injective (F := F) (d := d) (t := n) f hz
  have hc_bound : ∀ i, CFunc.poleOrder (c i) ≤ n := by
    intro i
    have h1 : CFunc.poleOrder ((b i).toCFunc f) ≤ n :=
      ParamG.poleOrder_toCFunc_le (F := F) (d := d) hdeg ⟨g, by omega⟩ hdn (b i)
    have h2 : CFunc.poleOrder (-((b' i).toCFunc f)) ≤ n := by
      rw [CFunc.poleOrder_neg]
      exact ParamG.poleOrder_toCFunc_le (F := F) (d := d) hdeg ⟨g, by omega⟩ hdn (b' i)
    have hsub : c i = (b i).toCFunc f + (-((b' i).toCFunc f)) := by
      simp [hc, sub_eq_add_neg]
    rw [hsub]
    exact (CFunc.poleOrder_add_le_gen hdeg ⟨g, by omega⟩ _ _).trans (max_le h1 h2)
  set S := Finset.univ.filter (fun i : Fin m => c i ≠ 0) with hS
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hc_ne
    exact ⟨i, by simp [hS, hi]⟩
  set i₀ := S.max' hSne with hi₀
  have hi₀S : i₀ ∈ S := Finset.max'_mem S hSne
  have hle : ∀ i ∈ S, i ≤ i₀ := fun i hi => Finset.le_max' S i hi
  have hc0 : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  have hnz : CFunc.normPoly (c i₀) ≠ 0 := by
    intro h0
    obtain ⟨hA, hB⟩ := (CFunc.normPoly_eq_zero_iff_gen hdeg ⟨g, by omega⟩ (c i₀)).mp h0
    exact hc0 (CFunc.ext hA hB)
  have hsp : CFunc.poleOrder (smonoG f g (i₀ : ℕ)) = min (2 * (i₀ : ℕ)) ((i₀ : ℕ) + g) :=
    CFunc.poleOrder_smonoG hdeg hd (i₀ : ℕ)
  have hpow_eq : CFunc.poleOrder (CFunc.powFrob p μ (smonoG f g (i₀ : ℕ)))
      = p ^ μ * min (2 * (i₀ : ℕ)) ((i₀ : ℕ) + g) := by
    rw [CFunc.poleOrder_powFrob_eq (p := p) hp2 (normPoly_smonoG_ne_zero hdeg hd (i₀ : ℕ)),
      hsp]
  have hpow_ne : CFunc.normPoly (CFunc.powFrob p μ (smonoG f g (i₀ : ℕ))) ≠ 0 := by
    rw [CFunc.normPoly_powFrob (p := p) hp2]
    exact pow_ne_zero _ (normPoly_smonoG_ne_zero hdeg hd _)
  have hterm_eq : CFunc.poleOrder
      (CFunc.mul (c i₀) (CFunc.powFrob p μ (smonoG f g (i₀ : ℕ))))
      = CFunc.poleOrder (c i₀) + p ^ μ * min (2 * (i₀ : ℕ)) ((i₀ : ℕ) + g) := by
    rw [CFunc.poleOrder_mul_eq hnz hpow_ne, hpow_eq]
  by_cases hi₀0 : (i₀ : ℕ) = 0
  · -- 只有常数项：`W = c i₀` 的单项式部分为 1
    have hsingle : S = {i₀} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨hi₀S, ?_⟩
      intro i hiS
      by_contra hii
      have hlt : i < i₀ := lt_of_le_of_ne (hle i hiS) hii
      have hlt' : (i : ℕ) < (i₀ : ℕ) := hlt
      rw [hi₀0] at hlt'
      omega
    have hW : WofG (f := f) (g := g) p μ m c
        = CFunc.mul (c i₀) (CFunc.powFrob p μ (smonoG f g (i₀ : ℕ))) := by
      unfold WofG
      rw [← Finset.sum_subset (Finset.filter_subset (fun i => c i ≠ 0) Finset.univ)
        (fun i _ hi => by
          have hci : c i = 0 := by
            by_contra h
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          rw [hci]
          exact CFunc.mul_zero' _)]
      rw [← hS, hsingle, Finset.sum_singleton]
    rw [hW]
    intro hzero
    have hz : CFunc.normPoly (CFunc.mul (c i₀) (CFunc.powFrob p μ (smonoG f g (i₀ : ℕ)))) = 0 := by
      rw [hzero]
      simp [CFunc.normPoly]
    rw [CFunc.normPoly_mul] at hz
    have hpz : CFunc.normPoly (CFunc.powFrob p μ (smonoG f g (i₀ : ℕ))) ≠ 0 := by
      rw [CFunc.normPoly_powFrob (p := p) hp2]
      exact pow_ne_zero _ (normPoly_smonoG_ne_zero hdeg hd _)
    exact (mul_ne_zero hnz hpz) hz
  · -- `i₀ ≥ 1`：最高项严格支配
    have hi0pos : 1 ≤ (i₀ : ℕ) := by omega
    have hdom : ∀ i ∈ S, i ≠ i₀ →
        CFunc.poleOrder (CFunc.mul (c i) (CFunc.powFrob p μ (smonoG f g (i : ℕ))))
          < CFunc.poleOrder (CFunc.mul (c i₀) (CFunc.powFrob p μ (smonoG f g (i₀ : ℕ)))) := by
      intro i hiS hii
      have hlt : i < i₀ := lt_of_le_of_ne (hle i hiS) hii
      have hspi : CFunc.poleOrder (smonoG f g (i : ℕ)) = min (2 * (i : ℕ)) ((i : ℕ) + g) :=
        CFunc.poleOrder_smonoG hdeg hd (i : ℕ)
      have hsp_lt : CFunc.poleOrder (smonoG f g (i : ℕ)) + 1
          ≤ CFunc.poleOrder (smonoG f g (i₀ : ℕ)) := by
        have hlt' : (i : ℕ) < (i₀ : ℕ) := hlt
        have hmono := CFunc.poleOrder_smonoG_strictMono hdeg hd hlt'
        omega
      have hup : CFunc.poleOrder (CFunc.mul (c i) (CFunc.powFrob p μ (smonoG f g (i : ℕ))))
          ≤ n + p ^ μ * (CFunc.poleOrder (smonoG f g (i₀ : ℕ)) - 1) := by
        refine (CFunc.poleOrder_mul_le (c i) (CFunc.powFrob p μ (smonoG f g (i : ℕ)))).trans ?_
        have h1 : CFunc.poleOrder (CFunc.powFrob p μ (smonoG f g (i : ℕ)))
            ≤ p ^ μ * CFunc.poleOrder (smonoG f g (i : ℕ)) :=
          CFunc.poleOrder_powFrob_le (p := p) hp2 μ _
        have h2 := hc_bound i
        have h3 : p ^ μ * CFunc.poleOrder (smonoG f g (i : ℕ))
            ≤ p ^ μ * (CFunc.poleOrder (smonoG f g (i₀ : ℕ)) - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have htop_ge : p ^ μ * CFunc.poleOrder (smonoG f g (i₀ : ℕ))
          ≤ CFunc.poleOrder (CFunc.mul (c i₀) (CFunc.powFrob p μ (smonoG f g (i₀ : ℕ)))) := by
        rw [hterm_eq, hsp]
        omega
      have hmid : n + p ^ μ * (CFunc.poleOrder (smonoG f g (i₀ : ℕ)) - 1)
          < p ^ μ * CFunc.poleOrder (smonoG f g (i₀ : ℕ)) := by
        have hpow : 0 < p ^ μ := pow_pos (Fact.out : p.Prime).pos μ
        have hval : p ^ μ * CFunc.poleOrder (smonoG f g (i₀ : ℕ))
            = p ^ μ * (CFunc.poleOrder (smonoG f g (i₀ : ℕ)) - 1) + p ^ μ := by
          rw [← Nat.mul_succ]
          congr 1
          omega
        omega
      omega
    have hW : WofG (f := f) (g := g) p μ m c
        = ∑ i ∈ S, CFunc.mul (c i) (CFunc.powFrob p μ (smonoG f g (i : ℕ))) := by
      unfold WofG
      rw [← Finset.sum_subset (Finset.filter_subset (fun i => c i ≠ 0) Finset.univ)
        (fun i _ hi => by
          have hci : c i = 0 := by
            by_contra h
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          rw [hci]
          exact CFunc.mul_zero' _)]
    have htop_ne : CFunc.normPoly (CFunc.mul (c i₀) (CFunc.powFrob p μ (smonoG f g (i₀ : ℕ)))) ≠ 0 := by
      rw [CFunc.normPoly_mul]
      refine mul_ne_zero hnz ?_
      rw [CFunc.normPoly_powFrob (p := p) hp2]
      exact pow_ne_zero _ (normPoly_smonoG_ne_zero hdeg hd _)
    have hWpole := CFunc.poleOrder_sum_eq_of_dominant_gen hdeg ⟨g, by omega⟩ S
      (fun i => CFunc.mul (c i) (CFunc.powFrob p μ (smonoG f g (i : ℕ)))) hi₀S htop_ne hdom
    rw [hW]
    intro hzero
    have hz0 : CFunc.poleOrder
        (∑ i ∈ S, CFunc.mul (c i) (CFunc.powFrob p μ (smonoG f g (i : ℕ)))) = 0 := by
      rw [hzero]
      simp [CFunc.poleOrder, CFunc.normPoly]
    rw [hWpole] at hz0
    have hpos : 0 < CFunc.poleOrder
        (CFunc.mul (c i₀) (CFunc.powFrob p μ (smonoG f g (i₀ : ℕ)))) := by
      rw [hterm_eq]
      have hpow : 0 < p ^ μ := pow_pos (Fact.out : p.Prime).pos μ
      have hspos : 0 < min (2 * (i₀ : ℕ)) ((i₀ : ℕ) + g) := by
        have := hi0pos
        omega
      have hmul : 0 < p ^ μ * min (2 * (i₀ : ℕ)) ((i₀ : ℕ) + g) :=
        Nat.mul_pos hpow hspos
      omega
    omega

/-! ## 辅助函数的存在性（维数比较） -/

/-- 维数比较：`e·(e−1) + (e+2g+2) + 1 < (e+2g+2)·((e−1)−g+1)`，即
`P−g+1 < m(n−g+1)`（`n = e−1`、`m = e+2g+2`、`P = en+m+g`）。 -/
theorem aux_dim_lt {g e : ℕ} (he : 2 * g + 2 ≤ e) :
    e * (e - 1) + (e + 2 * g + 2) + 1 < (e + 2 * g + 2) * ((e - 1) - g + 1) := by
  have h1 : (e - 1) - g + 1 = e - g := by omega
  rw [h1]
  have hcastl : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 :=
    Nat.cast_sub (by omega : 1 ≤ e)
  have hcastr : ((e - g : ℕ) : ℤ) = (e : ℤ) - g :=
    Nat.cast_sub (by omega : g ≤ e)
  have hgoal : ((e * (e - 1) + (e + 2 * g + 2) + 1 : ℕ) : ℤ)
      < (((e + 2 * g + 2) * (e - g) : ℕ) : ℤ) := by
    push_cast [hcastl, hcastr]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (e : ℤ) - 2 * g - 2 by omega)
      (show (0 : ℤ) ≤ (g : ℤ) + 2 by omega)]
  exact_mod_cast hgoal

/-- 极点阶预算的算术：`(e−1) + e·((e+2g+2)+g−1) ≤ e² + (3g+2)·e`。 -/
theorem aux_poleBound (g e : ℕ) :
    (e - 1) + e * ((e + 2 * g + 2) + g - 1) ≤ e ^ 2 + (3 * g + 2) * e := by
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · subst h0
    simp
  · have h1 : (e + 2 * g + 2) + g - 1 = e + 3 * g + 1 := by omega
    rw [h1]
    have hcastl : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 :=
      Nat.cast_sub (by omega : 1 ≤ e)
    have hgoal : (((e - 1) + e * (e + 3 * g + 1) : ℕ) : ℤ)
        ≤ ((e ^ 2 + (3 * g + 2) * e : ℕ) : ℤ) := by
      push_cast [hcastl]
      nlinarith
    exact_mod_cast hgoal

/-- **Bombieri 辅助函数存在性（任意亏格）**：`q = p^(2μ)`、`deg f = 2g+1`、
`2g+2 ≤ p^μ` 时存在非零 `W`，极点阶 `≤ q + (3g+2)√q`，且在曲线
`y²=f(x)` 的全部 `F_q`-点上消失。 -/
theorem exists_auxiliary_gen (hp2 : p ≠ 2) (hdeg : f.natDegree = d) (hd : d = 2 * g + 1)
    (hcard : Fintype.card F = p ^ (2 * μ)) (he : 2 * g + 2 ≤ p ^ μ) :
    ∃ W : CFunc f, W ≠ 0 ∧ CFunc.poleOrder W ≤ (p ^ μ) ^ 2 + (3 * g + 2) * p ^ μ ∧
      ∀ x y : F, y ^ 2 = f.eval x → CFunc.eval W x y = 0 := by
  classical
  have hodd : Odd d := ⟨g, by omega⟩
  set e := p ^ μ with hedef
  set n := e - 1 with hndef
  set m := e + 2 * g + 2 with hmdef
  set P := e * n + (m + g) with hPdef
  have hn_lt : n < p ^ μ := by omega
  have hdn : d ≤ n := by omega
  have hPn : d ≤ P := by omega
  have h2e : 2 ≤ p ^ μ := by omega
  have hq1 : 1 < Fintype.card F := by
    rw [hcard, show 2 * μ = μ * 2 from by ring, pow_mul]
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have hμ : μ ≠ 0 := by
      rintro rfl
      simp only [pow_zero] at h2e
      omega
    exact Nat.one_lt_pow (by norm_num : (2 : ℕ) ≠ 0) (Nat.one_lt_pow hμ hp1)
  have hcard_dom : Fintype.card (Fin m → ParamG F d n)
      = Fintype.card F ^ (m * (n - g + 1)) := by
    rw [Fintype.card_fun, ParamG.card_paramG (F := F) (d := d) (g := g) hd hdn,
      Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  have hcard_cod : Fintype.card (ParamG F d P) = Fintype.card F ^ (P - g + 1) :=
    ParamG.card_paramG (F := F) (d := d) (g := g) hd hPn
  have hPsub : P - g + 1 = e * n + m + 1 := by omega
  have hdim : P - g + 1 < m * (n - g + 1) := by
    rw [hPsub, hndef, hmdef]
    exact aux_dim_lt (by omega : 2 * g + 2 ≤ e)
  have hcard_lt : Fintype.card (ParamG F d P) < Fintype.card (Fin m → ParamG F d n) := by
    rw [hcard_dom, hcard_cod]
    exact Nat.pow_lt_pow_right hq1 hdim
  have hle : ∀ b : Fin m → ParamG F d n,
      CFunc.poleOrder (deltaG (f := f) (d := d) (g := g) p μ n m b) ≤ P := by
    intro b
    refine (poleOrder_deltaG_le (p := p) (μ := μ) hp2 hdeg hd (fun i => ?_)).trans ?_
    · exact ParamG.poleOrder_toCFunc_le (F := F) (d := d) hdeg hodd hdn (b i)
    · rw [hPdef, ← hedef]
      omega
  obtain ⟨b, b', hne, henc⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun b : Fin m → ParamG F d n =>
      ParamG.ofCFunc (F := F) (d := d) hdeg hodd P hPn
        (deltaG (f := f) (d := d) (g := g) p μ n m b) (hle b)) hcard_lt
  have hδ : deltaG (f := f) (d := d) (g := g) p μ n m b
      = deltaG (f := f) (d := d) (g := g) p μ n m b' := by
    calc deltaG (f := f) (d := d) (g := g) p μ n m b
        = (ParamG.ofCFunc (F := F) (d := d) hdeg hodd P hPn
            (deltaG (f := f) (d := d) (g := g) p μ n m b) (hle b)).toCFunc f :=
          (ParamG.toCFunc_ofCFunc hdeg hodd P hPn _ (hle b)).symm
      _ = (ParamG.ofCFunc (F := F) (d := d) hdeg hodd P hPn
            (deltaG (f := f) (d := d) (g := g) p μ n m b') (hle b')).toCFunc f := by
          rw [henc]
      _ = deltaG (f := f) (d := d) (g := g) p μ n m b' :=
          ParamG.toCFunc_ofCFunc hdeg hodd P hPn _ (hle b')
  refine ⟨WofG (f := f) (g := g) p μ m (fun i => (b i).toCFunc f - (b' i).toCFunc f),
    ?_, ?_, ?_⟩
  · exact WofG_ne_zero (p := p) (μ := μ) hp2 hdeg hd hdn hn_lt hne
  · have hb : ∀ i, CFunc.poleOrder ((b i).toCFunc f - (b' i).toCFunc f) ≤ n := by
      intro i
      have h1 : CFunc.poleOrder ((b i).toCFunc f) ≤ n :=
        ParamG.poleOrder_toCFunc_le (F := F) (d := d) hdeg hodd hdn (b i)
      have h2 : CFunc.poleOrder (-((b' i).toCFunc f)) ≤ n := by
        rw [CFunc.poleOrder_neg]
        exact ParamG.poleOrder_toCFunc_le (F := F) (d := d) hdeg hodd hdn (b' i)
      have hsub : (b i).toCFunc f - (b' i).toCFunc f
          = (b i).toCFunc f + (-((b' i).toCFunc f)) := by
        rw [sub_eq_add_neg]
      rw [hsub]
      exact (CFunc.poleOrder_add_le_gen hdeg hodd _ _).trans (max_le h1 h2)
    have hbound := poleOrder_WofG_le (p := p) (μ := μ) hp2 hdeg hd hb
    refine hbound.trans ?_
    rw [← hedef, hndef, hmdef]
    exact aux_poleBound g e
  · intro x y hy
    exact eval_WofG_eq_zero (p := p) (μ := μ) hp2 hdeg hd hcard hδ hy

namespace CFunc

/-- **仿射点数上界（任意亏格）**：`N_aff ≤ q + (3g+2)e`。 -/
theorem affCount_le_of_aux_gen (hp2 : p ≠ 2) {f : F[X]} {d g : ℕ}
    (hdeg : f.natDegree = d) (hd : d = 2 * g + 1)
    (hcard : Fintype.card F = p ^ (2 * μ)) (he : 2 * g + 2 ≤ p ^ μ) :
    affCount f ≤ Fintype.card F + (3 * g + 2) * p ^ μ := by
  classical
  obtain ⟨W, hWne, hpole, hvan⟩ :=
    exists_auxiliary_gen (p := p) (μ := μ) (f := f) (d := d) (g := g)
      hp2 hdeg hd hcard he
  have hnorm : normPoly W ≠ 0 := by
    intro h0
    apply hWne
    obtain ⟨hA, hB⟩ := (normPoly_eq_zero_iff_gen hdeg ⟨g, by omega⟩ W).mp h0
    exact CFunc.ext hA hB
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
  have hle2 : vanishCount W ≤ poleOrder W := vanishCount_le_natDegree_gen hnorm
  have hpole' : poleOrder W ≤ Fintype.card F + (3 * g + 2) * p ^ μ := by
    rw [hcard, show 2 * μ = μ * 2 from by ring, pow_mul]
    exact hpole
  exact hle.trans (hle2.trans hpole')

/-- **仿射点数上界（实形式，任意亏格）**：`N_aff ≤ q + (3g+2)√q`。 -/
theorem affCount_le_sqrt_gen (hp2 : p ≠ 2) {f : F[X]} {d g : ℕ}
    (hdeg : f.natDegree = d) (hd : d = 2 * g + 1)
    (hcard : Fintype.card F = p ^ (2 * μ)) (he : 2 * g + 2 ≤ p ^ μ) :
    (affCount f : ℝ) ≤ (Fintype.card F : ℝ) + (3 * g + 2) * Real.sqrt (Fintype.card F : ℝ) := by
  have h := affCount_le_of_aux_gen (p := p) (μ := μ) (f := f) (d := d) (g := g)
    hp2 hdeg hd hcard he
  have hsqrt : Real.sqrt (Fintype.card F : ℝ) = (p ^ μ : ℝ) := by
    have hsq : ((p ^ μ : ℕ) : ℝ) ^ 2 = (Fintype.card F : ℝ) := by
      rw [hcard, show 2 * μ = μ * 2 from by ring, pow_mul]
      push_cast
      ring
    rw [← hsq, Real.sqrt_sq (by positivity), Nat.cast_pow]
  have hcast : (affCount f : ℝ) ≤ (Fintype.card F : ℝ) + (3 * g + 2) * (p ^ μ : ℝ) := by
    exact_mod_cast h
  rw [hsqrt]
  exact hcast

/-- **仿射点数的双侧界（任意亏格，二次扭曲）**：`|N_aff − q| ≤ (3g+2)√q`。 -/
theorem affCount_abs_le_sqrt_gen (hp2 : p ≠ 2) {f : F[X]} {d g : ℕ}
    (hdeg : f.natDegree = d) (hd : d = 2 * g + 1)
    (hcard : Fintype.card F = p ^ (2 * μ)) (he : 2 * g + 2 ≤ p ^ μ) :
    |(affCount f : ℝ) - (Fintype.card F : ℝ)|
      ≤ (3 * g + 2) * Real.sqrt (Fintype.card F : ℝ) := by
  classical
  have hk : ringChar F ≠ 2 := by
    rw [ringChar.eq (R := F) p]
    exact hp2
  obtain ⟨d₀, hd₀⟩ := quadraticChar_exists_neg_one (F := F) hk
  have hd0 : d₀ ≠ 0 := by
    intro h0
    rw [h0, quadraticChar_zero] at hd₀
    norm_num at hd₀
  set f' : F[X] := C d₀ * f with hf'
  have hCd : (C d₀ : F[X]) ≠ 0 := by
    rw [Polynomial.C_ne_zero]
    exact hd0
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hdeg
    omega
  have hf'deg : f'.natDegree = d := by
    rw [hf', Polynomial.natDegree_mul hCd hf0, Polynomial.natDegree_C, hdeg]
    omega
  have hupf := affCount_le_sqrt_gen (p := p) (μ := μ) (f := f) (d := d) (g := g)
    hp2 hdeg hd hcard he
  have hupg := affCount_le_sqrt_gen (p := p) (μ := μ) (f := f') (d := d) (g := g)
    hp2 hf'deg hd hcard he
  have hcf : (affCount f : ℤ) = Fintype.card F + ∑ x : F, quadraticChar F (f.eval x) := by
    have := card_pts_eq (K := F) hk (fun x : F => f.eval x)
    simpa [affCount] using this
  have hcg : (affCount f' : ℤ) = Fintype.card F + ∑ x : F, quadraticChar F (f'.eval x) := by
    have := card_pts_eq (K := F) hk (fun x : F => f'.eval x)
    simpa [affCount] using this
  have hsum : (∑ x : F, quadraticChar F (f'.eval x))
      = quadraticChar F d₀ * ∑ x : F, quadraticChar F (f.eval x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hf']
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    exact (quadraticChar F).map_mul d₀ (f.eval x)
  have hrelZ : (affCount f' : ℤ) - Fintype.card F
      = -((affCount f : ℤ) - Fintype.card F) := by
    rw [hcf, hcg, hsum, hd₀]
    ring
  have hrel : (affCount f' : ℝ) - (Fintype.card F : ℝ)
      = -((affCount f : ℝ) - (Fintype.card F : ℝ)) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hrelZ
    push_cast at h
    linarith
  have h1 : (affCount f : ℝ) - (Fintype.card F : ℝ)
      ≤ (3 * g + 2) * Real.sqrt (Fintype.card F : ℝ) := by linarith
  have h2 : -((affCount f : ℝ) - (Fintype.card F : ℝ))
      ≤ (3 * g + 2) * Real.sqrt (Fintype.card F : ℝ) := by
    rw [← hrel]
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

end CFunc

end Construction

end FormalDerivativeRiemann
