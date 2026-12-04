import FormalDerivativeRiemann.KummerWVanishGen

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般 `m` 的 `δ` 像空间权重界与有限碰撞（逻辑块 S75）

若每个单项式 `s_i=X^{a_i}y^{j_i}` 的权重不超过 `V`，且 `V` 也覆盖所有
列基线 `k·d`，则 `δ_f(c)=Σ c_i^{(f)}s_i` 的每一列权重至多 `f·t+V`。
本块先证明同一输出列上的有限和保持统一权重界，再用 S67 的 Frobenius
权重估计与 S61 的卷积次可加性得到结论。

最后记录任意有限类型间的鸽巢碰撞：值域基数严格小于定义域时，
存在两个不同参数有相同像。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F]

/-- 权重界给出多项式次数的除法界（包括零多项式）。 -/
theorem natDegree_le_div_of_kummerWeight_le {m d B j : ℕ} (hm : 0 < m)
    {A : F[X]} (h : kummerWeight d m j A ≤ B) :
    A.natDegree ≤ (B - j * d) / m := by
  unfold kummerWeight at h
  have hjd : j * d ≤ B := Nat.le_trans (Nat.le_add_right _ _) h
  apply (Nat.le_div_iff_mul_le hm).mpr
  have hle : m * A.natDegree ≤ B - j * d := Nat.le_sub_of_add_le' h
  simpa [Nat.mul_comm] using hle

/-- **同一列有限和的权重保持**：所有项及基线 `r·d` 均 `≤B`。 -/
theorem kummerWeight_sum_le {m d B r : ℕ} (hm : 0 < m)
    {ι : Type*} (s : Finset ι) (A : ι → F[X])
    (hbase : r * d ≤ B)
    (h : ∀ i ∈ s, kummerWeight d m r (A i) ≤ B) :
    kummerWeight d m r (∑ i ∈ s, A i) ≤ B := by
  classical
  have hdeg : ∀ i ∈ s, (A i).natDegree ≤ (B - r * d) / m :=
    fun i hi => natDegree_le_div_of_kummerWeight_le hm (h i hi)
  have hsum : (∑ i ∈ s, A i).natDegree ≤ (B - r * d) / m :=
    Polynomial.natDegree_sum_le_of_forall_le s A hdeg
  unfold kummerWeight
  have hdiv : m * ((B - r * d) / m) ≤ B - r * d := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self (B - r * d) m
  have hcomp : r * d + (B - r * d) = B := Nat.add_sub_of_le hbase
  calc
    r * d + m * (∑ i ∈ s, A i).natDegree
        ≤ r * d + m * ((B - r * d) / m) := Nat.add_le_add_left (Nat.mul_le_mul_left m hsum) _
    _ ≤ r * d + (B - r * d) := Nat.add_le_add_left hdiv _
    _ = B := hcomp

/-- 单列单项式的各列权重不超过其最大基线与 `v_j` 的共同上界 `V`。 -/
theorem kummerWeight_cfuncMSingle_le {m d V : ℕ} {D : F[X]}
    (j : Fin m) {B : F[X]} (hV : j.val * d + m * B.natDegree ≤ V)
    (hbase : ∀ k : Fin m, k.val * d ≤ V) (k : Fin m) :
    kummerWeight d m k.val ((cfuncMSingle (D := D) j B).A k) ≤ V := by
  by_cases hkj : k = j
  · subst k
    simpa only [cfuncMSingle_A_self, kummerWeight] using hV
  · rw [cfuncMSingle_A_ne j k B hkj]
    unfold kummerWeight
    simp only [Polynomial.natDegree_zero, Nat.mul_zero, Nat.add_zero]
    exact hbase k

/-- **`δ_f` 的列权重界**：`f·t+V`。 -/
theorem kummerWeight_deltaM_le {m d f q' t V : ℕ} (hm : 0 < m)
    (hf : f = m * q' + 1) {D : F[X]} (hD : D.natDegree ≤ d)
    {ι : Type*} (s : Finset ι) (c : ι → CFuncM m D)
    (j : ι → Fin m) (a : ι → ℕ)
    (hc : ∀ i ∈ s, ∀ k : Fin m, kummerWeight d m k.val ((c i).A k) ≤ t)
    (hV : ∀ i ∈ s, kummerWeight (F := F) d m (j i).val (Polynomial.X ^ a i) ≤ V)
    (hbase : ∀ k : Fin m, k.val * d ≤ V)
    (r : Fin m) :
    kummerWeight d m r.val ((deltaM D f s c j a).A r) ≤ f * t + V := by
  classical
  change kummerWeight d m r.val (∑ i ∈ s, mulMColumn m D (frobM D f (c i)).A
    (cfuncMSingle (D := D) (j i) (Polynomial.X ^ a i)).A r) ≤ f * t + V
  apply kummerWeight_sum_le hm
  · exact (hbase r).trans (Nat.le_add_left _ _)
  · intro i hi
    have hfrob : ∀ k : Fin m, kummerWeight d m k.val ((frobM D f (c i)).A k) ≤ f * t :=
      kummerWeight_frobM_le_of_le hm hf hD (hc i hi)
    have hs : ∀ k : Fin m,
        kummerWeight d m k.val
          ((cfuncMSingle (D := D) (j i) (Polynomial.X ^ a i)).A k)
        ≤ V := by
      apply kummerWeight_cfuncMSingle_le (j i) _ hbase
      exact hV i hi
    have hmul := kummerWeight_mulMColumn_le hD (frobM D f (c i)).A
      (cfuncMSingle (D := D) (j i) (Polynomial.X ^ a i)).A hfrob hs r
    have htarget : f * t + V = f * t + V := rfl
    exact hmul

/-- **有限鸽巢碰撞**。 -/
theorem exists_collision_of_card_lt {α β : Type*} [Fintype α] [Fintype β]
    (δ : α → β) (hcard : Fintype.card β < Fintype.card α) :
    ∃ b b' : α, b ≠ b' ∧ δ b = δ b' :=
  Fintype.exists_ne_map_eq_of_card_lt δ hcard

end Kummer
end FormalDerivativeRiemann
