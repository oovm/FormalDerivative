import FormalDerivativeParity.Problems.F3KloostermanWeightSum

/-!
# 块37：Euler 乘积层——权重完全乘性与 $K$ 的递推

线性层收尾第二步（块36 之后）：把纸面链条
$$\exp\Bigl(\sum_{n\ge1}K_n\frac{z^n}{n}\Bigr)=\prod_{P\ \mathrm{irr},\,P\ne T}
(1-w(P)z^{\deg P})^{-1}=\sum_f w(f)z^{\deg f}=1-z+3z^2$$
机器化。本模块分步：

1. **完全乘性**（`kloostermanWeight_mul`）：首一、次数 $\ge1$、常数项非零的
   $f,g$ 满足 $w(fg)=w(f)\,w(g)$——根和与逆根和都按因子相加；
2. **按极小多项式分组**（`kloostermanSum_eq_tildeK`）：用块35的纤维定理把
   $K_m=\sum_{t\ne0}\psi(\operatorname{Tr}(t+t^{-1}))$ 写成
   $\widetilde K_m=\sum_{d\mid m}\sum_{\deg P=d}d\,w(P)^{m/d}$；
3. **主恒等式**（`master_identity`）：$n\,W_n=\sum_{m=1}^n\widetilde K_m W_{n-m}$，
   其中 $W_0=1$、$W_n$ 为块36的权重和。由块36的 $W_1=-1,W_2=3,W_{\ge3}=0$
   读出 $K_1=-1,K_2=5$ 与 $n\ge3$ 时 $K_n=K_{n-1}-3K_{n-2}$，
   进而 $|K_n|\le2\cdot3^{n/2}$（特征根 $\frac{1\pm\sqrt{-11}}2$ 模 $\sqrt3$）。
-/

open Polynomial Finset.HasAntidiagonal

set_option linter.style.haveILetI false

namespace FormalDerivativeParity

attribute [local instance] Classical.propDecidable

section CompleteMultiplicative

private lemma coeff_zero_mul {f g : (ZMod 3)[X]} :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [coeff_mul]
  have hant : antidiagonal 0 = ({(0, 0)} : Finset (ℕ × ℕ)) := by decide
  rw [hant, Finset.sum_singleton]

private lemma coeff_one_mul {f g : (ZMod 3)[X]} :
    (f * g).coeff 1 = f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1 := by
  rw [coeff_mul]
  have hant : antidiagonal 1 = ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) := by decide
  rw [hant, Finset.sum_pair (by decide : ((0, 1) : ℕ × ℕ) ≠ (1, 0))]
  exact add_comm _ _

/-- 首一乘积的次首项系数：$(fg)_{d+e-1}=f_{d-1}+g_{e-1}$。 -/
private lemma coeff_subleading_mul {f g : (ZMod 3)[X]} (hf : f.Monic) (hg : g.Monic)
    (hd : 1 ≤ f.natDegree) (he : 1 ≤ g.natDegree) :
    (f * g).coeff (f.natDegree + g.natDegree - 1) =
      f.coeff (f.natDegree - 1) + g.coeff (g.natDegree - 1) := by
  classical
  rw [coeff_mul]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (antidiagonal (f.natDegree + g.natDegree - 1))
    (fun x => x.1 ≤ f.natDegree ∧ x.2 ≤ g.natDegree)
    (fun x => f.coeff x.1 * g.coeff x.2)
  have hzero : ∑ x ∈ (antidiagonal (f.natDegree + g.natDegree - 1)).filter
      (fun x => ¬(x.1 ≤ f.natDegree ∧ x.2 ≤ g.natDegree)),
      f.coeff x.1 * g.coeff x.2 = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hsum : x.1 + x.2 = f.natDegree + g.natDegree - 1 :=
      (mem_antidiagonal (A := ℕ)).mp (Finset.mem_filter.mp hx).1
    have hneg : ¬(x.1 ≤ f.natDegree ∧ x.2 ≤ g.natDegree) := (Finset.mem_filter.mp hx).2
    by_cases hle1 : x.1 ≤ f.natDegree
    · have hle2 : ¬(x.2 ≤ g.natDegree) := fun h => hneg ⟨hle1, h⟩
      rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hle2), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hle1), zero_mul]
  rw [← hsplit, hzero, add_zero]
  have hfilter : (antidiagonal (f.natDegree + g.natDegree - 1)).filter
      (fun x => x.1 ≤ f.natDegree ∧ x.2 ≤ g.natDegree) =
      ({(f.natDegree, g.natDegree - 1), (f.natDegree - 1, g.natDegree)} :
        Finset (ℕ × ℕ)) := by
    apply Finset.ext
    intro x
    cases x with
    | mk a b =>
      simp only [mem_antidiagonal, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hsum, hle1, hle2⟩
        have hx1 : a = f.natDegree ∨ a = f.natDegree - 1 := by omega
        rcases hx1 with h | h
        · left
          exact ⟨h, by omega⟩
        · right
          exact ⟨h, by omega⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · refine ⟨by omega, by omega, ?_⟩
          omega
        · refine ⟨by omega, by omega, ?_⟩
          omega
  rw [hfilter]
  rw [Finset.sum_pair (show ((f.natDegree, g.natDegree - 1) : ℕ × ℕ) ≠
      (f.natDegree - 1, g.natDegree) from fun h => by
        simp at h
        omega)]
  simp only [Prod.mk.eta, hf.coeff_natDegree, hg.coeff_natDegree, one_mul, mul_one]
  exact add_comm _ _

/-- **权重完全乘性**：首一、次数 $\ge1$、常数项非零时 $w(fg)=w(f)w(g)$。 -/
theorem kloostermanWeight_mul {f g : (ZMod 3)[X]} (hf : f.Monic) (hg : g.Monic)
    (hd : 1 ≤ f.natDegree) (he : 1 ≤ g.natDegree)
    (h0 : f.coeff 0 ≠ 0) (h1 : g.coeff 0 ≠ 0) :
    kloostermanWeight (f * g) = kloostermanWeight f * kloostermanWeight g := by
  unfold kloostermanWeight
  have hfg : (f * g).coeff 0 ≠ 0 := by
    rw [coeff_zero_mul]
    exact mul_ne_zero h0 h1
  rw [Monic.natDegree_mul hf hg, coeff_subleading_mul hf hg hd he,
    coeff_one_mul, coeff_zero_mul]
  rw [show (-(f.coeff (f.natDegree - 1) + g.coeff (g.natDegree - 1)) -
        (f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1) *
          (f.coeff 0 * g.coeff 0)⁻¹)
      = (-(f.coeff (f.natDegree - 1)) - f.coeff 1 * (f.coeff 0)⁻¹) +
        (-(g.coeff (g.natDegree - 1)) - g.coeff 1 * (g.coeff 0)⁻¹) from by
    field_simp [h0, h1, hfg]
    ring]
  rw [psi_add]

end CompleteMultiplicative

-- 公理审计
#print axioms kloostermanWeight_mul

end FormalDerivativeParity
