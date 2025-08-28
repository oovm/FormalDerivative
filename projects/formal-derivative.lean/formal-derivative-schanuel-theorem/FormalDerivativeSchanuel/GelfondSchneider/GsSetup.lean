import FormalDerivativeSchanuel.GelfondSchneider.ConfluentDet
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Gelfond–Schneider：乘法格上的形式权导子取值

第三个逻辑块：GS 插值矩阵的具体设置。

* 频率：\(\lambda_{mn}=m+nb\)（乘法格权重），\(0\leqslant m,n<D\)；
* 节点：\(t_s=(s+1)\log a\)，\(0\leqslant s<K\)；
* 形式权导子取值：
  \[
  \left.\frac{\mathrm{d}^{j}}{\mathrm{d}t^{j}}\mathrm{e}^{\lambda_{mn}t}\right|_{t=t_s}
  =\lambda_{mn}^{\,j}\,a^{m(s+1)}\gamma^{n(s+1)},\qquad \gamma=a^{b};
  \]
* 行列数经等价 `e : Fin K × Fin R ≃ Fin D × Fin D` 对齐，
  由带重数插值行列式非零得 \(\delta\ne 0\)。
-/

namespace FormalDerivativeSchanuel
namespace GelfondSchneider

open SixExponentials

/-- Confluent 取值矩阵的逐元形式。 -/
@[simp] theorem confluentMat_apply {ι : Type*} [Fintype ι] {K : Type*} [Fintype K]
    (μ : ι → ℝ) (t : K → ℝ) (R : ℕ) (e : ι ≃ K × Fin R) (i j : ι) :
    confluentMat μ t R e i j = μ i ^ (e j).2.val * Real.exp (μ i * t (e j).1) := rfl

/-- 乘法格频率 \(\lambda_{mn}=m+nb\)。 -/
noncomputable def gsFreq (b : ℝ) (D : ℕ) : Fin D × Fin D → ℝ :=
  fun mn => (mn.1 : ℝ) + (mn.2 : ℝ) * b

/-- 对数节点 \(t_s=(s+1)\log a\)。 -/
noncomputable def gsNode (a : ℝ) (K : ℕ) : Fin K → ℝ :=
  fun s => ((s.val + 1 : ℕ) : ℝ) * Real.log a

/-- \(b\) 无理蕴含频率互异。 -/
theorem gsFreq_injective {b : ℝ} (hb : Irrational b) (D : ℕ) :
    Function.Injective (gsFreq b D) := by
  classical
  intro p q hpq
  obtain ⟨m1, n1⟩ := p
  obtain ⟨m2, n2⟩ := q
  simp only [gsFreq] at hpq
  have hdiff : ((m1 : ℝ) - (m2 : ℝ)) = ((n2 : ℝ) - (n1 : ℝ)) * b := by linarith
  have hn : (n1 : ℤ) = (n2 : ℤ) := by
    by_contra hne
    apply hb
    refine ⟨Rat.divInt ((m1 : ℤ) - (m2 : ℤ)) ((n2 : ℤ) - (n1 : ℤ)), ?_⟩
    have key : (Rat.divInt ((m1 : ℤ) - (m2 : ℤ)) ((n2 : ℤ) - (n1 : ℤ)) : ℝ)
        = ((m1 : ℝ) - (m2 : ℝ)) / ((n2 : ℝ) - (n1 : ℝ)) := by
      norm_cast
    rw [key]
    have hne' : ((n2 : ℝ) - (n1 : ℝ)) ≠ 0 := by
      intro h
      exact hne (by exact_mod_cast (sub_eq_zero.mp h).symm)
    rw [div_eq_iff hne', mul_comm]
    exact hdiff
  have hm : (m1 : ℤ) = (m2 : ℤ) := by
    have hz : ((n2 : ℝ) - (n1 : ℝ)) = 0 := by
      exact_mod_cast sub_eq_zero.mpr hn.symm
    rw [hz] at hdiff
    simp only [zero_mul, sub_eq_zero] at hdiff
    exact_mod_cast hdiff
  exact Prod.ext (Fin.ext (by exact_mod_cast hm)) (Fin.ext (by exact_mod_cast hn))

/-- \(a>0\)、\(a\ne 1\) 蕴含节点互异。 -/
theorem gsNode_injective {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) (K : ℕ) :
    Function.Injective (gsNode a K) := by
  intro s t h
  have hlog : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha0 ha1
  have h2 : ((s.val + 1 : ℕ) : ℝ) = ((t.val + 1 : ℕ) : ℝ) := by
    apply mul_left_cancel₀ hlog
    simpa [gsNode, mul_comm, mul_left_comm, mul_assoc] using h
  have h2' : s.val + 1 = t.val + 1 := by exact_mod_cast h2
  exact Fin.ext (Nat.succ.inj h2')

/-- 形式权导子取值：迭代导数等于频率幂乘指数值。 -/
theorem gsEntry_deriv (a b : ℝ) (D K : ℕ) (mn : Fin D × Fin D) (s : Fin K) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ => Real.exp (gsFreq b D mn * t)) (gsNode a K s) =
      gsFreq b D mn ^ j * Real.exp (gsFreq b D mn * gsNode a K s) :=
  iteratedDeriv_exp_mul (gsFreq b D mn) j (gsNode a K s)

/-- 指数值化为代数数幂：\(\mathrm{e}^{\lambda_{mn}t_s}=a^{m(s+1)}\gamma^{n(s+1)}\)。 -/
theorem gsEntry_exp {a b γ : ℝ} (ha : 0 < a) (hγ : γ = Real.exp (b * Real.log a))
    (D K : ℕ) (mn : Fin D × Fin D) (s : Fin K) :
    Real.exp (gsFreq b D mn * gsNode a K s) =
      a ^ (mn.1.val * (s.val + 1)) * γ ^ (mn.2.val * (s.val + 1)) := by
  obtain ⟨m, n⟩ := mn
  have h1 : ((m : ℝ) + (n : ℝ) * b) * (((s.val + 1 : ℕ) : ℝ) * Real.log a)
      = (m : ℝ) * (s.val + 1) * Real.log a +
        (n : ℝ) * (s.val + 1) * (b * Real.log a) := by
    push_cast
    ring
  have h2 : Real.exp ((m : ℝ) * (s.val + 1) * Real.log a) =
      a ^ (m.val * (s.val + 1)) := by
    have h21 : (m : ℝ) * (s.val + 1) * Real.log a =
        ((m.val * (s.val + 1) : ℕ) : ℝ) * Real.log a := by
      push_cast
      ring
    rw [h21, Real.exp_nat_mul, Real.exp_log ha]
  have h3 : Real.exp ((n : ℝ) * (s.val + 1) * (b * Real.log a)) =
      γ ^ (n.val * (s.val + 1)) := by
    have h31 : (n : ℝ) * (s.val + 1) * (b * Real.log a) =
        ((n.val * (s.val + 1) : ℕ) : ℝ) * (b * Real.log a) := by
      push_cast
      ring
    rw [h31, Real.exp_nat_mul, ← hγ]
  simp only [gsFreq, gsNode]
  rw [h1, Real.exp_add, h2, h3]

/-- `Fin (K * R) ≃ Fin K × Fin R`（按基数构造）。 -/
noncomputable def finProdEquiv (K R : ℕ) : Fin (K * R) ≃ Fin K × Fin R :=
  Fintype.equivOfCardEq (by simp [Fintype.card_fin, Fintype.card_prod])

/-- GS 插值行列式：行是乘法格频率，列是（节点，导数阶）。 -/
noncomputable def gsDelta (a b : ℝ) (D K R : ℕ)
    (e : Fin (K * R) ≃ Fin D × Fin D) : ℝ :=
  (confluentMat (fun i => gsFreq b D (e i)) (gsNode a K) R
    (finProdEquiv K R)).det

/-- **GS 插值行列式非零**。 -/
theorem gsDelta_ne_zero {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) (hb : Irrational b)
    (D K R : ℕ) (e : Fin (K * R) ≃ Fin D × Fin D) :
    gsDelta a b D K R e ≠ 0 := by
  have hμinj : Function.Injective (fun i : Fin (K * R) => gsFreq b D (e i)) := by
    show Function.Injective (gsFreq b D ∘ e)
    exact (gsFreq_injective hb D).comp e.injective
  exact det_confluentMat_ne_zero (fun i => gsFreq b D (e i)) hμinj
    (gsNode a K) (gsNode_injective ha0 ha1 K) R (finProdEquiv K R)

end GelfondSchneider
end FormalDerivativeSchanuel
