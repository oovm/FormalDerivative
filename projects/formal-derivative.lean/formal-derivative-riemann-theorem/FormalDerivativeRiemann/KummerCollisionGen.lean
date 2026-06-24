import FormalDerivativeRiemann.KummerWMaxGen

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 参数空间中的 `δ` 碰撞（逻辑块 S78）

取有限指标集 `ι`，每个参数 `b i` 属于 `ParamM m d t`，并令
`c_i=cfuncMOfParam D (b i)`。若所有 selected monomial 的权重不超过 `V`，
且 `V` 覆盖所有列基线 `k·d`，则 `δ_f(b)` 的每一列权重至多 `P=f·t+V`，
故可装回 `ParamM m d P`。

在维数公式条件齐备时，两边基数分别为
`q^{|ι|(t-g+1)}` 与 `q^{P-g+1}`；指数不等式给出两个不同参数
`b≠b'` 且 `δ_f(b)=δ_f(b')`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `cfuncMOfParam` 是单射。 -/
theorem cfuncMOfParam_injective {m d t : ℕ} (D : F[X]) :
    Function.Injective (cfuncMOfParam (F := F) (m := m) (d := d) (t := t) D) := by
  intro b b' h
  funext j
  have hj := congrArg (fun u : CFuncM m D => u.A j) h
  exact Subtype.ext hj

/-- 把 `δ_f` 的输出装入参数空间。 -/
noncomputable def deltaParamM {m d t f q' V P : ℕ}
    (hm : 0 < m) (hf : f = m * q' + 1) {D : F[X]} (hD : D.natDegree ≤ d)
    (ht : (m - 1) * d ≤ t)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι → Fin m) (a : ι → ℕ)
    (hV : ∀ i, kummerWeight (F := F) d m (j i).val (X ^ a i) ≤ V)
    (hbase : ∀ k : Fin m, k.val * d ≤ V) (hP : P = f * t + V)
    (hPbase : ∀ r : Fin m, r.val * d ≤ P)
    (b : ι → ParamM (F := F) m d t) : ParamM (F := F) m d P := by
  let c : ι → CFuncM m D := fun i => cfuncMOfParam D (b i)
  exact fun r => ⟨(deltaM D f Finset.univ c j a).A r,
    mem_columnSpace_of_weight hm (hPbase r) (by
      have hbound := kummerWeight_deltaM_le (t := t) (V := V)
        hm hf hD Finset.univ c j a
        (fun i hi k => by
          have hkd : k.val * d ≤ t :=
            (Nat.mul_le_mul_right d (by omega : k.val ≤ m - 1)).trans ht
          exact kummerWeight_cfuncMOfParam_le hm hkd (b i) k.isLt)
        (fun i hi => hV i) hbase r
      rw [hP]
      exact hbound)⟩

/-- **参数碰撞定理**：像空间指数小于定义域总指数时产生碰撞。 -/
theorem exists_collision_paramM
    {m d t f q' V P g A : ℕ} (hm : 0 < m) (hd1 : 1 ≤ d)
    (hco : Nat.Coprime m d) (ht : (m - 1) * d ≤ t)
    (hg : 2 * g = (m - 1) * (d - 1)) (hA : 2 * A = m * (m - 1))
    (hf : f = m * q' + 1) {D : F[X]} (hD : D.natDegree ≤ d)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι → Fin m) (a : ι → ℕ)
    (hV : ∀ i, kummerWeight (F := F) d m (j i).val (X ^ a i) ≤ V)
    (hbase : ∀ k : Fin m, k.val * d ≤ V) (hP : P = f * t + V)
    (hPdim : (m - 1) * d ≤ P)
    (hexp : P - g + 1 < Fintype.card ι * (t - g + 1)) :
    ∃ b b' : ι → ParamM (F := F) m d t, b ≠ b' ∧
      deltaM D f Finset.univ (fun i => cfuncMOfParam D (b i)) j a
        = deltaM D f Finset.univ (fun i => cfuncMOfParam D (b' i)) j a := by
  have hPbase : ∀ r : Fin m, r.val * d ≤ P := by
    intro r
    exact (Nat.mul_le_mul_right d (by omega : r.val ≤ m - 1)).trans hPdim
  let δ : (ι → ParamM (F := F) m d t) → ParamM (F := F) m d P :=
    deltaParamM hm hf hD ht j a hV hbase hP hPbase
  have hdom : Fintype.card (ι → ParamM (F := F) m d t)
      = Fintype.card F ^ (Fintype.card ι * (t - g + 1)) := by
    rw [Fintype.card_fun, card_ParamM_eq m d t g A hm hd1 hco ht hg hA,
      ← pow_mul, Nat.mul_comm (t - g + 1)]
  have hcod : Fintype.card (ParamM (F := F) m d P)
      = Fintype.card F ^ (P - g + 1) :=
    card_ParamM_eq m d P g A hm hd1 hco hPdim hg hA
  have hlt : Fintype.card (ParamM (F := F) m d P)
      < Fintype.card (ι → ParamM (F := F) m d t) := by
    rw [hdom, hcod]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card hexp
  obtain ⟨b, b', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt δ hlt
  refine ⟨b, b', hne, ?_⟩
  apply CFuncM.ext
  intro r
  have hr := congrArg (fun z : ParamM (F := F) m d P => (z r : F[X])) heq
  exact hr

end Kummer
end FormalDerivativeRiemann
