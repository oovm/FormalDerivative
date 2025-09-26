import Mathlib.Algebra.Polynomial.Div
import FormalDerivativeParity.Problems.DivisibilityCounts

/-!
# 高段完整参数化（line-7 直接短证明 §四 的初等双射）

固定大域强哥德巴赫的验收依据是把窗口化到 SS Corollary 6.1。其唯一初等输入是高段
（$k>K$）的"完整参数化"：给定 $G = B H + R$（$B$ 首一 $m$ 次、$H$ 首一 $d+1$ 次、
$\deg R < m$），则满足 $G + X = B A$、$X$ 首一 $m+d$ 次、$A$ 首一 $d+1$ 次的对 $(X,A)$
**恰好一次**由 $g \in \mathcal M_d$ 给出：
$$X = (B - R) + B g, \qquad A = (H + 1) + g.$$
本模块机器化该双射，使验收证明的初等核不依赖纸面。解析输入（Corollary 6.1 的
相关和界）仍是文献黑箱。
-/

namespace FormalDerivativeParity

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- 完整参数化正向 $g \mapsto ((B-R)+Bg,\ (H+1)+g)$。 -/
noncomputable def hiFwd (B R H g : K[X]) : K[X] × K[X] := ((B - R) + B * g, (H + 1) + g)

/-- 完整参数化逆向 $(X,A) \mapsto A - H - 1$。 -/
noncomputable def hiInv (H : K[X]) (p : K[X] × K[X]) : K[X] := p.2 - H - 1

/-- **正向落集**：$g$ 首一 $d$ 次 $\Rightarrow$ $\text{hiFwd}$ 给出首一 $m+d$ 次的 $X$、
首一 $d+1$ 次的 $A$，且 $G + X = B A$。 -/
theorem hiFwd_mem {B H R G : K[X]} {m d : ℕ}
    (hB : B.Monic) (hm : B.natDegree = m)
    (hH : H.Monic) (hHd : H.natDegree = d + 1)
    (hR : R.natDegree < m) (hG : G = B * H + R) (hd : 1 ≤ d)
    {g : K[X]} (hgmonic : g.Monic) (hgd : g.natDegree = d) :
    (hiFwd B R H g).1.Monic ∧ (hiFwd B R H g).1.natDegree = m + d ∧
      (hiFwd B R H g).2.Monic ∧ (hiFwd B R H g).2.natDegree = d + 1 ∧
      G + (hiFwd B R H g).1 = B * (hiFwd B R H g).2 := by
  have hBR : (B - R).Monic ∧ (B - R).natDegree = m := by
    rw [sub_eq_add_neg]
    refine monic_add_of_degree_lt hB hm ?_
    rw [degree_neg]
    exact lt_of_le_of_lt degree_le_natDegree (mod_cast hR)
  have hBg : (B * g).Monic ∧ (B * g).natDegree = m + d := by
    refine ⟨Monic.mul hB hgmonic, ?_⟩
    rw [Monic.natDegree_mul hB hgmonic, hm, hgd]
  have hX : (hiFwd B R H g).1.Monic ∧ (hiFwd B R H g).1.natDegree = m + d := by
    show ((B - R) + B * g).Monic ∧ ((B - R) + B * g).natDegree = m + d
    rw [add_comm]
    refine monic_add_of_degree_lt hBg.1 hBg.2 ?_
    rw [degree_eq_natDegree hBR.1.ne_zero, hBR.2]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_add_of_pos_right hd)
  have hH1 : (H + 1).Monic ∧ (H + 1).natDegree = d + 1 :=
    monic_add_of_degree_lt hH hHd (by
      rw [degree_one]
      exact WithBot.coe_lt_coe.mpr (Nat.succ_pos d))
  have hA : (hiFwd B R H g).2.Monic ∧ (hiFwd B R H g).2.natDegree = d + 1 := by
    show ((H + 1) + g).Monic ∧ ((H + 1) + g).natDegree = d + 1
    refine monic_add_of_degree_lt hH1.1 hH1.2 ?_
    rw [degree_eq_natDegree hgmonic.ne_zero, hgd]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d)
  have hGA : G + (hiFwd B R H g).1 = B * (hiFwd B R H g).2 := by
    show G + ((B - R) + B * g) = B * ((H + 1) + g)
    rw [hG]
    ring
  exact ⟨hX.1, hX.2, hA.1, hA.2, hGA⟩

/-- **逆复合**：$\text{hiInv}\circ\text{hiFwd} = \mathrm{id}$。 -/
theorem hiInv_hiFwd {B H R : K[X]} {g : K[X]} :
    hiInv H (hiFwd B R H g) = g := by
  show (H + 1) + g - H - 1 = g
  ring

/-- **正复合**：在满足 $G + X = B A$ 且 $G = B H + R$ 的对上 $\text{hiFwd}\circ\text{hiInv} = \mathrm{id}$。 -/
theorem hiFwd_hiInv {B H R G X A : K[X]} (hG : G = B * H + R)
    (hrel : G + X = B * A) :
    hiFwd B R H (hiInv H (X, A)) = (X, A) := by
  have hBH : B * H = G - R := by rw [hG]; ring
  have hBA : B * A = G + X := hrel.symm
  refine Prod.ext ?_ ?_
  · show (B - R) + B * (A - H - 1) = X
    rw [mul_sub, mul_sub, mul_one, hBA, hBH]
    ring
  · show (H + 1) + (A - H - 1) = A
    ring

end FormalDerivativeParity
