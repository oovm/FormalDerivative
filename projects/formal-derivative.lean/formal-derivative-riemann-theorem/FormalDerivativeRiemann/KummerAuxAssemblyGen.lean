import FormalDerivativeRiemann.KummerCollisionGen
import FormalDerivativeRiemann.KummerPointBoundGen

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般 `m` 的 Bombieri 辅助函数装配与点数界（逻辑块 S79）

给定参数碰撞 `b≠b'` 且 `δ_f(b)=δ_f(b')`，令 `c_i=b_i-b'_i`。
若 `t<e` 且 `(j_i,a_i)` 两两不同，则 S77 保证 `W≠0`，S73 保证它在所有
`F`-有理曲线点消失。S69 与 S72 给出

`deg Norm(W) ≤ t + e·max_i w_i`

（`w_i=j_i d+m a_i`），再由 S74 得仿射消失点数
`≤m(t+e·max_i w_i)`。

本块把这些事实装配为一个定理；参数存在性与具体 `t,P,Q` 的选择由
S78 和后续算术块负责。这里仍不是整塔一致平方根界。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 仿射曲线 `y^m=D(x)` 的 `F`-有理点。 -/
noncomputable def kummerAffineCurvePoints (m : ℕ) (D : F[X]) :
    Finset (F × F) :=
  Finset.univ.filter (fun p : F × F => p.2 ^ m = D.eval p.1)

/-- 参数差的各列权重不超过 `t`。 -/
theorem kummerWeight_sub_param {m d t : ℕ} (hm : 0 < m)
    (ht : (m - 1) * d ≤ t) {D : F[X]}
    (b b' : ParamM (F := F) m d t) (k : Fin m) :
    kummerWeight d m k.val
      ((cfuncMOfParam D b - cfuncMOfParam D b').A k) ≤ t := by
  have hkd : k.val * d ≤ t :=
    (Nat.mul_le_mul_right d (by omega : k.val ≤ m - 1)).trans ht
  have hb := kummerWeight_cfuncMOfParam_le hm hkd b k.isLt
  have hb' := kummerWeight_cfuncMOfParam_le hm hkd b' k.isLt
  change kummerWeight d m k.val ((b k : F[X]) - (b' k : F[X])) ≤ t
  unfold kummerWeight at *
  by_cases h : (b k : F[X]) - (b' k : F[X]) = 0
  · rw [h, Polynomial.natDegree_zero, Nat.mul_zero, Nat.add_zero]
    exact hkd
  · have hdeg := Polynomial.natDegree_sub_le (b k : F[X]) (b' k : F[X])
    have hmul : m * ((b k : F[X]) - (b' k : F[X])).natDegree
        ≤ m * (max (b k : F[X]).natDegree (b' k : F[X]).natDegree) :=
      Nat.mul_le_mul_left m hdeg
    have hmax : m * (max (b k : F[X]).natDegree (b' k : F[X]).natDegree)
        ≤ t - k.val * d := by
      by_cases hmax : (b k : F[X]).natDegree ≤ (b' k : F[X]).natDegree
      · rw [max_eq_right hmax]
        exact Nat.le_sub_of_add_le' hb'
      · rw [max_eq_left (le_of_not_ge hmax)]
        exact Nat.le_sub_of_add_le' hb
    have hsub : m * ((b k : F[X]) - (b' k : F[X])).natDegree ≤ t - k.val * d :=
      hmul.trans hmax
    omega

/-- **碰撞后的辅助函数非零且全点消失，并满足范数次数与消失点数界**。 -/
theorem collision_aux_point_bound
    {m d e q q' t V p E j : ℕ} (hm : 0 < m) (hco : Nat.Coprime m d)
    (he : e = m * q + 1) (ht_e : t < e) (ht : (m - 1) * d ≤ t)
    (hj : e = p ^ E) (hf : p ^ j = m * q' + 1)
    (hcard : Fintype.card F = p ^ (E + j))
    {D : F[X]} (hD0 : D ≠ 0) (hD : D.natDegree = d)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Fact p.Prime] [CharP F p]
    (s : Finset ι) (b b' : ι → ParamM (F := F) m d t)
    (jdx : ι → Fin m) (a : ι → ℕ)
    (hinj : Set.InjOn (fun i => ((jdx i).val, a i)) s)
    (hne : b ≠ b')
    (hδ : deltaM D (p ^ j) s (fun i => cfuncMOfParam D (b i)) jdx a
      = deltaM D (p ^ j) s (fun i => cfuncMOfParam D (b' i)) jdx a)
    {x y : F} (hy : y ^ m = D.eval x) :
    cfuncMEval
      (WofM D e q s (fun i => cfuncMOfParam D (b i) - cfuncMOfParam D (b' i)) jdx a)
      x y = 0 := by
  exact cfuncMEval_WofM_sub_eq_zero_of_deltaM_eq hm he hf hj hcard
    s (fun i => cfuncMOfParam D (b i)) (fun i => cfuncMOfParam D (b' i)) jdx a hδ x y hy

/-- **碰撞辅助函数的完整点数界**（`s=Finset.univ`）。 -/
theorem collision_aux_card_le
    {m d e q q' t V p E j : ℕ} (hm : 0 < m) (hco : Nat.Coprime m d)
    (he : e = m * q + 1) (ht_e : t < e) (ht : (m - 1) * d ≤ t)
    (hE : e = p ^ E) (hf : p ^ j = m * q' + 1)
    (hcard : Fintype.card F = p ^ (E + j))
    {D : F[X]} (hD0 : D ≠ 0) (hD : D.natDegree = d)
    (hDunit : ¬ IsUnit D) (hsf : Squarefree D)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Fact p.Prime] [CharP F p]
    (b b' : ι → ParamM (F := F) m d t)
    (jdx : ι → Fin m) (a : ι → ℕ)
    (hinj : Set.InjOn (fun i => ((jdx i).val, a i)) (Finset.univ : Finset ι))
    (hne : b ≠ b')
    (hδ : deltaM D (p ^ j) Finset.univ (fun i => cfuncMOfParam D (b i)) jdx a
      = deltaM D (p ^ j) Finset.univ (fun i => cfuncMOfParam D (b' i)) jdx a)
    (hV : ∀ i, kummerWeight (F := F) d m (jdx i).val (X ^ a i) ≤ V)
    (hbase : ∀ k : Fin m, k.val * d ≤ V) :
    let c : ι → CFuncM m D := fun i => cfuncMOfParam D (b i) - cfuncMOfParam D (b' i)
    let W : CFuncM m D := WofM D e q Finset.univ c jdx a
    (normM m D (cfuncMPoly W)).natDegree ≤ t + e * V ∧
    (kummerAffineCurvePoints m D).card ≤ m * (t + e * V) := by
  classical
  let c : ι → CFuncM m D := fun i => cfuncMOfParam D (b i) - cfuncMOfParam D (b' i)
  let W : CFuncM m D := WofM D e q Finset.univ c jdx a
  have hc : ∀ i ∈ (Finset.univ : Finset ι), ∀ k : Fin m,
      kummerWeight d m k.val ((c i).A k) ≤ t :=
    fun i _ k => kummerWeight_sub_param hm ht (b i) (b' i) k
  have hcne : ∃ i ∈ (Finset.univ : Finset ι), c i ≠ 0 := by
    have hex : ∃ i, b i ≠ b' i := by
      by_contra h
      push Not at h
      apply hne
      funext i
      exact h i
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, Finset.mem_univ i, ?_⟩
    intro hci
    have hzero : c i = 0 := hci
    have hA := congrArg (fun u : CFuncM m D => u.A (jdx i)) hzero
    have hsub : (cfuncMOfParam D (b i)).A (jdx i)
        - (cfuncMOfParam D (b' i)).A (jdx i) = 0 := by
      simpa [c, CFuncM.sub_A, CFuncM.zero_A] using hA
    have hfun : b i = b' i := by
      funext k
      apply Subtype.ext
      have hci0 : c i = 0 := hci
      have hAk := congrArg (fun u : CFuncM m D => u.A k) hci0
      have hsubk : (cfuncMOfParam D (b i)).A k
          - (cfuncMOfParam D (b' i)).A k = 0 := by
        simpa [c, CFuncM.sub_A, CFuncM.zero_A] using hAk
      exact sub_eq_zero.mp hsubk
    exact False.elim (hi hfun)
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
  have hdegN : (normM m D (cfuncMPoly W)).natDegree ≤ t + e * V :=
    natDegree_normM_cfuncM_le_of_all_weight hm hD.le hWweight
  have hcardN := card_vanishing_le_normM_of_squarefree m hm hD0 hDunit hsf hWne
  have hall : ∀ p ∈ kummerAffineCurvePoints m D, cfuncMEval W p.1 p.2 = 0 := by
    intro p hp
    rw [kummerAffineCurvePoints, Finset.mem_filter] at hp
    exact collision_aux_point_bound (V := V) hm hco he ht_e ht hE hf hcard hD0 hD
      Finset.univ b b' jdx a hinj hne hδ hp.2
  have hCZ : kummerAffineCurvePoints m D =
      Finset.univ.filter (fun p : F × F =>
        p.2 ^ m = D.eval p.1 ∧ cfuncMEval W p.1 p.2 = 0) := by
    ext p
    simp only [kummerAffineCurvePoints, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hp
      exact ⟨hp, hall p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)⟩
    · exact fun h => h.1
  refine ⟨hdegN, ?_⟩
  rw [hCZ]
  exact hcardN.trans (Nat.mul_le_mul_left m hdegN)

end Kummer
end FormalDerivativeRiemann
