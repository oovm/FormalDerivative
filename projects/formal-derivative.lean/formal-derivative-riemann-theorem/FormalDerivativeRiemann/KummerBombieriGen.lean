import FormalDerivativeRiemann.KummerPointCountSharpGen
import FormalDerivativeRiemann.KummerCollisionGen

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般 `m` 的 Bombieri 主估计接口（逻辑块 S81）

本块把参数碰撞后的辅助函数装配与 S80 的锐利计数合并：

* 参数差 `c_i=b_i-b'_i` 的各列权重 `≤t`；
* 若 `b≠b'`，则某个 `c_i≠0`；
* 若单项式参数对单射、`t<e`，最高权重论证给出 `W≠0`；
* 碰撞 `δ_f(b)=δ_f(b')` 与 `#F=p^{E+j}` 给出全点消失；
* S80 给出 `#曲线点≤t+eV+d`，其中 `V` 是单项式权重的统一上界。

定理保留 `e,f,t,V` 的算术前提。具体取 `p^s,p^r` 并验证碰撞不等式、
整塔一致性与 `√Q` 系数属于后续算术/塔层工作；本块不声称一般 RH。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **碰撞辅助函数的锐利点数上界**。 -/
theorem collision_aux_sharp_card_le
    {m d e q q' t V p E j : ℕ} (hm : 0 < m) (hco : Nat.Coprime m d)
    (he : e = m * q + 1) (ht_e : t < e) (ht : (m - 1) * d ≤ t)
    (hE : e = p ^ E) (hf : p ^ j = m * q' + 1)
    (hcard : Fintype.card F = p ^ (E + j))
    {D : F[X]} (hD0 : D ≠ 0) (hD : D.natDegree = d)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Fact p.Prime] [CharP F p]
    (b b' : ι → ParamM (F := F) m d t)
    (jdx : ι → Fin m) (a : ι → ℕ)
    (hinj : Set.InjOn (fun i => ((jdx i).val, a i)) (Finset.univ : Finset ι))
    (hne : b ≠ b')
    (hδ : deltaM D (p ^ j) Finset.univ (fun i => cfuncMOfParam D (b i)) jdx a
      = deltaM D (p ^ j) Finset.univ (fun i => cfuncMOfParam D (b' i)) jdx a)
    (hV : ∀ i, kummerWeight (F := F) d m (jdx i).val (X ^ a i) ≤ V)
    (hbase : ∀ k : Fin m, k.val * d ≤ V)
    {R : Finset F} (hRcard : R.card = m) (hRroot : ∀ ζ ∈ R, ζ ^ m = 1) :
    (kummerAffineCurvePoints m D).card ≤ t + e * V + d := by
  classical
  let c : ι → CFuncM m D := fun i => cfuncMOfParam D (b i) - cfuncMOfParam D (b' i)
  let W : CFuncM m D := WofM D e q Finset.univ c jdx a
  have hc : ∀ i ∈ (Finset.univ : Finset ι), ∀ k : Fin m,
      kummerWeight d m k.val ((c i).A k) ≤ t :=
    fun i _ k => kummerWeight_sub_param hm ht (b i) (b' i) k
  have hex : ∃ i, b i ≠ b' i := by
    by_contra h
    push Not at h
    apply hne
    funext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  have hci : c i ≠ 0 := by
    intro hzero
    apply hi
    funext k
    apply Subtype.ext
    have hAk := congrArg (fun u : CFuncM m D => u.A k) hzero
    have hsub : (cfuncMOfParam D (b i)).A k
        - (cfuncMOfParam D (b' i)).A k = 0 := by
      simpa [c, CFuncM.sub_A, CFuncM.zero_A] using hAk
    exact sub_eq_zero.mp hsub
  have hcne : ∃ i ∈ (Finset.univ : Finset ι), c i ≠ 0 :=
    ⟨i, Finset.mem_univ i, hci⟩
  have hWne : W ≠ 0 := by
    obtain ⟨r, hr⟩ := exists_WofMColumn_ne_zero_of_pair_inj
      hm hco he ht_e hD0 hD Finset.univ c jdx a hinj hc hcne
    intro hW0
    apply hr
    have hAr := congrArg (fun u : CFuncM m D => u.A r) hW0
    exact hAr
  have hWweight : ∀ r : Fin m, kummerWeight d m r.val (W.A r) ≤ t + e * V := by
    intro r
    have hbaseB : r.val * d ≤ t + e * V := by
      have he1 : 1 ≤ e := by omega
      have hrb : r.val * d ≤ V := hbase r
      nlinarith
    unfold W WofM WofMColumn
    apply kummerWeight_sum_le hm Finset.univ
      (fun i => mulMColumn m D (c i).A
        (cfuncMSingle (D := D) (jdx i) (frobMonoB D e q (jdx i).val (a i))).A r)
      hbaseB
    intro i hi
    have hfrob : ∀ k : Fin m,
        kummerWeight d m k.val
          ((frobM D e (cfuncMSingle (D := D) (jdx i) (X ^ a i))).A k) ≤ e * V := by
      intro k
      have hs : kummerWeight d m k.val
          ((cfuncMSingle (D := D) (jdx i) (X ^ a i)).A k) ≤ V :=
        kummerWeight_cfuncMSingle_le (jdx i) (hV i) hbase k
      exact (kummerWeight_frobM_le hm he hD.le
        (cfuncMSingle (D := D) (jdx i) (X ^ a i)) k).trans
        (Nat.mul_le_mul_left e hs)
    have hterm := kummerWeight_mulMColumn_le hD.le (c i).A
      (frobM D e (cfuncMSingle (D := D) (jdx i) (X ^ a i))).A (hc i hi) hfrob r
    have heq : mulMColumn m D (c i).A
        (cfuncMSingle (D := D) (jdx i) (frobMonoB D e q (jdx i).val (a i))).A r
        = mulMColumn m D (c i).A
          (frobM D e (cfuncMSingle (D := D) (jdx i) (X ^ a i))).A r := by
      rw [frobM_cfuncMSingle_X_pow hm he D (jdx i) (a i)]
    rw [heq]
    exact hterm.trans_eq (by omega)
  have hvan : ∀ x y : F, y ^ m = D.eval x → cfuncMEval W x y = 0 := by
    intro x y hy
    exact collision_aux_point_bound (V := V) hm hco he ht_e ht hE hf hcard hD0 hD
      Finset.univ b b' jdx a hinj hne hδ hy
  have hsharp := card_kummerAffineCurvePoints_le_weight_add_d
    hm hD0 hD hRcard hRroot W hWne hvan hWweight
  exact hsharp

/-- **从维数/碰撞算术直接到曲线点数界**。 -/
theorem exists_collision_and_card_le
    {m d t f q' V P g A e q p E j : ℕ} (hm : 0 < m) (hd1 : 1 ≤ d)
    (hco : Nat.Coprime m d) (htdim : (m - 1) * d ≤ t)
    (hg : 2 * g = (m - 1) * (d - 1)) (hA : 2 * A = m * (m - 1))
    (hf : f = m * q' + 1) {D : F[X]} (hDle : D.natDegree ≤ d)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Fact p.Prime] [CharP F p]
    (jdx : ι → Fin m) (a : ι → ℕ)
    (hV : ∀ i, kummerWeight (F := F) d m (jdx i).val (X ^ a i) ≤ V)
    (hbase : ∀ k : Fin m, k.val * d ≤ V) (hP : P = f * t + V)
    (hPdim : (m - 1) * d ≤ P)
    (hexp : P - g + 1 < Fintype.card ι * (t - g + 1))
    (he : e = m * q + 1) (ht_e : t < e)
    (hE : e = p ^ E) (hj : f = p ^ j)
    (hcard : Fintype.card F = p ^ (E + j))
    (hD0 : D ≠ 0) (hD : D.natDegree = d)
    (hinj : Set.InjOn (fun i => ((jdx i).val, a i)) (Finset.univ : Finset ι))
    {R : Finset F} (hRcard : R.card = m) (hRroot : ∀ ζ ∈ R, ζ ^ m = 1) :
    (kummerAffineCurvePoints m D).card ≤ t + e * V + d := by
  have hcoll := exists_collision_paramM (m := m) hm hd1 hco htdim hg hA hf hDle
    jdx a hV hbase hP hPdim hexp
  obtain ⟨b, b', hne, hδ⟩ := hcoll
  have hpj : p ^ j = m * q' + 1 := hj.symm.trans hf
  have hδ' : deltaM D (p ^ j) Finset.univ (fun i => cfuncMOfParam D (b i)) jdx a
      = deltaM D (p ^ j) Finset.univ (fun i => cfuncMOfParam D (b' i)) jdx a := by
    simpa [hj] using hδ
  apply collision_aux_sharp_card_le hm hco he ht_e htdim hE hpj hcard hD0 hD
    b b' jdx a hinj hne hδ' hV hbase hRcard hRroot

end Kummer
end FormalDerivativeRiemann
