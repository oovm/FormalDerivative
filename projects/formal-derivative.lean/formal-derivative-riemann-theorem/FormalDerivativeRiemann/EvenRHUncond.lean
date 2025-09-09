import FormalDerivativeRiemann.EvenSubtowerBombieri
import FormalDerivativeRiemann.EvenRootBound
import FormalDerivativeRiemann.FunctionFieldRHGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 偶数次函数域 RH：无条件闭合（逻辑块 D）

第三十四轮的停点是"偶数次只剩一条分析输入"：
`∀ s ≥ 1, ‖BQ (chiResC D) (2s)‖ ≤ (3g+4)·q^s`。

本文件用倒数平移的子塔界（`BQ_two_mul_le_of_bombieri_even`：
`‖BQ (chiResC D) (2rs)‖ ≤ (3g+2)·q^{rs} + 1`，仅对 `2rs` 层）配合
阈值形式的幂和引理 `norm_le_sqrt_of_eventual_powerSum_bound` 关闭它：

* 取 `D` 的首一不可约因子 `P`，`r = deg P`，令 `γ_i := α_i^{2r}`；
* 幂和恒等式 `Σ_i γ_i^s = -BQ (chiResC D) (2rs)`（`sum_alphaFam_pow` +
  `sum_pow_roots_gen`，消失性由见证元给出）；
* 子塔界给 `‖Σ γ^s‖ ≤ (3g+3)·(q^r)^s`（`s ≥ 2g+2` 后自动满足域大小条件）；
* 引理得 `‖γ_i‖ ≤ q^r`，即 `‖α_i‖^{2r} ≤ q^r`，开方得 `‖α_i‖ ≤ √q`；
* 接 `EvenCriticalLine`：`u ≠ 1` 的零点 `‖u‖² = q⁻¹`、`Re s = 1/2`。

至此**偶数次与奇数次对称**：`FunctionFieldRHGen`（奇）+ 本文件（偶）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p m : ℕ} [Fact p.Prime] [CharP F p]

/-- **偶数次逆根模长上界（无条件）**：`deg D = 2g+2`（`g ≥ 1`）首一平方自由时
每个逆根 `‖α‖ ≤ √q`。 -/
theorem norm_alphaFam_le_sqrt_uncond_even {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 2) (hg : 1 ≤ g) (hsf : Squarefree D) :
    ∀ i : Fin (RPoly D d).roots.toList.length,
      ‖alphaFam D d i‖ ≤ Real.sqrt (Fintype.card F) := by
  classical
  obtain ⟨m, hcardF⟩ := exists_card_eq_prime_pow (F := F) (p := p)
  -- 见证元 ⇒ 消失性
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  have hev : Even d := ⟨g + 1, by omega⟩
  have hk : ringChar F ≠ 2 := by
    rw [ringChar.eq (R := F) p]
    exact hp2
  obtain ⟨u, -, hcop, hchi⟩ := exists_witness_etaQ hev hD hd hd0 hsf hk
  have hvan : ∀ n, d ≤ n → AQ (chiResC D) n = 0 :=
    fun n hn => AQ_chiResC_eq_zero_of_witness hev hD hd hd0 hcop hchi hn
  have hpos : 0 < D.natDegree := by rw [hd]; omega
  -- 首一不可约因子 P，r = deg P ≥ 1
  obtain ⟨P, hPm, hPi, hPd⟩ := exists_monic_irreducible_dvd hD hpos
  set r : ℕ := P.natDegree with hrdef
  have hr1 : 1 ≤ r := Irreducible.natDegree_pos hPi
  -- 非空索引族
  have hcardPos : 0 < (RPoly D d).roots.toList.length := by
    rw [Multiset.length_toList, card_roots_RPoly hd1, hdg]
    omega
  haveI : Nonempty (Fin (RPoly D d).roots.toList.length) := ⟨⟨0, hcardPos⟩⟩
  -- ## 幂和恒等式：`Σ_i α_i^{2rs} = -BQ (chiResC D) (2rs)`
  have hpow : ∀ s : ℕ, 1 ≤ s →
      (∑ i : Fin (RPoly D d).roots.toList.length,
          (alphaFam D d i ^ (2 * r)) ^ s) = -BQ (chiResC D) (2 * r * s) := by
    intro s hs
    have h1 : (∑ i : Fin (RPoly D d).roots.toList.length,
        (alphaFam D d i ^ (2 * r)) ^ s)
        = ∑ i : Fin (RPoly D d).roots.toList.length, (alphaFam D d i ^ 2) ^ (r * s) :=
      sum_congr rfl fun i _ => calc
        (alphaFam D d i ^ (2 * r)) ^ s = alphaFam D d i ^ (2 * r * s) :=
          (pow_mul _ _ _).symm
        _ = alphaFam D d i ^ (2 * (r * s)) := by
          congr 1
          rw [Nat.mul_assoc]
        _ = (alphaFam D d i ^ 2) ^ (r * s) := pow_mul _ _ _
    rw [h1, sum_alphaFam_pow_two_mul hpos hvan hd1 (r * s) (by nlinarith)]
    congr 1
    rw [Nat.mul_assoc]
  -- ## 域大小阈值：`s ≥ 2g+2` 后 `2g+2 ≤ q^{rs}`
  have hthreshold : ∀ s : ℕ, 2 * g + 2 ≤ s →
      2 * g + 2 ≤ Fintype.card F ^ (r * s) := by
    intro s hs
    have hq : 2 ≤ Fintype.card F := by
      have := Fintype.one_lt_card (α := F)
      omega
    have hs2 : s ≤ Fintype.card F ^ s :=
      Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < Fintype.card F))
    have hrs : Fintype.card F ^ s ≤ Fintype.card F ^ (r * s) :=
      Nat.pow_le_pow_right (by omega : 1 ≤ Fintype.card F) (by nlinarith)
    omega
  -- ## 一致增长界（阈值形式）
  have hbound : ∀ n : ℕ, 2 * g + 2 ≤ n →
      ‖∑ i : Fin (RPoly D d).roots.toList.length,
          (alphaFam D d i ^ (2 * r)) ^ n‖
        ≤ (3 * g + 3 : ℝ) * Real.sqrt ((Fintype.card F : ℝ) ^ (2 * r)) ^ n := by
    intro n hn
    have hB := BQ_two_mul_le_of_bombieri_even hp2 hD hd hdg hsf hcardF
      P hPm hPi hPd (rfl) hr1 n (by nlinarith) (hthreshold n hn)
    rw [hpow n (by nlinarith), norm_neg] at *
    have hsqrt : Real.sqrt ((Fintype.card F : ℝ) ^ (2 * r))
        = (Fintype.card F : ℝ) ^ r := by
      rw [show (2 : ℕ) * r = r * 2 from by ring, pow_mul,
        Real.sqrt_sq (by positivity)]
    have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (r * n) := by
      have hb : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
        have := Fintype.one_lt_card (α := F)
        exact_mod_cast this.le
      calc (1 : ℝ) = (1 : ℝ) ^ (r * n) := (one_pow _).symm
        _ ≤ (Fintype.card F : ℝ) ^ (r * n) := by gcongr
    have hqr : ((Fintype.card F : ℝ) ^ r) ^ n = (Fintype.card F : ℝ) ^ (r * n) :=
      (pow_mul _ _ _).symm
    rw [hsqrt, hqr]
    have h2 : (3 * g + 2 : ℝ) * (Fintype.card F : ℝ) ^ (r * n) + 1
        ≤ (3 * g + 3 : ℝ) * (Fintype.card F : ℝ) ^ (r * n) := by
      nlinarith
    exact hB.trans h2
  -- ## 引理 ⇒ `‖γ_i‖ ≤ q^r` ⇒ `‖α_i‖ ≤ √q`
  have hmain := norm_le_sqrt_of_eventual_powerSum_bound
    (α := fun i : Fin (RPoly D d).roots.toList.length => alphaFam D d i ^ (2 * r))
    (C := (3 * g + 3 : ℝ)) (Q := (Fintype.card F : ℝ) ^ (2 * r)) (N₀ := 2 * g + 2)
    (by omega) (by positivity) (by positivity) hbound
  intro i
  have hi := hmain i
  rw [norm_pow] at hi
  have hsqrt2 : Real.sqrt ((Fintype.card F : ℝ) ^ (2 * r))
      = (Fintype.card F : ℝ) ^ r := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    rw [show (Fintype.card F : ℝ) ^ r * (Fintype.card F : ℝ) ^ r
        = (Fintype.card F : ℝ) ^ (r + r) from (pow_add _ _ _).symm]
    congr 1
    omega
  rw [hsqrt2] at hi
  have hqr : (Fintype.card F : ℝ) ^ r
      = (Real.sqrt (Fintype.card F : ℝ)) ^ (2 * r) := by
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  rw [hqr] at hi
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _)
    (by omega : (2 * r : ℕ) ≠ 0)).mp hi

/-- **偶数次 RH（零点模长，无条件）**：`u ≠ 1` 的零点满足 `‖u‖² = q⁻¹`。 -/
theorem normSq_LPoly_root_uncond_even {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 2) (hg : 1 ≤ g) (hsf : Squarefree D)
    {u : ℂ} (hu : (LPoly D d).eval u = 0) (hu1 : u ≠ 1) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ :=
  LPoly_root_normSq_eq_even hp2 hD hd hdg hsf
    (forall_mem_roots_le_sqrt (norm_alphaFam_le_sqrt_uncond_even hp2 hD hd hdg hg hsf)) hu hu1

/-- **偶数次函数域 RH（临界线，无条件）**：`u ≠ 1` 的零点写作 `u = q^{-s}` 时
`Re s = 1/2`。 -/
theorem LPoly_critical_line_uncond_even {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 2) (hg : 1 ≤ g) (hsf : Squarefree D)
    {u s : ℂ} (hu : (LPoly D d).eval u = 0) (hu1 : u ≠ 1)
    (hs : u = (Fintype.card F : ℂ) ^ (-s)) : s.re = 1 / 2 :=
  LPoly_critical_line_even hp2 hD hd hdg hsf
    (forall_mem_roots_le_sqrt (norm_alphaFam_le_sqrt_uncond_even hp2 hD hd hdg hg hsf))
    hu hu1 hs

/-! ## 全层 Bombieri 界（第三十四轮原始目标的具名出口） -/

/-- **偶数次全层 Bombieri 界（无条件）**：对**所有** `s ≥ 1`，

  `‖BQ (chiResC D) (2s)‖ ≤ (3g+4)·q^s`

（实际给出锐利的 `1 + 2g·q^s`）。这正是第三十四轮列为"唯一分析输入"、
`EvenRootBound.norm_alphaFam_le_sqrt_even` 假设 `hb` 的那条命题——
现在由根结构直接导出：`RPoly D d` 有一个根 `1`，其余 `2g` 个根模长 `√q`，
Newton 幂和 `B_{2s} = -Σ α^{2s}` 逐项三角即得。

注意与 `BQ_two_mul_le_of_bombieri_even`（子塔 `2rs` 层、含 `+1`）的方向关系：
子塔界是**输入**（Stepanov 只在奇数次模型上跑），本定理是其**下游推论**，
供直接引用，不必重做 Stepanov。 -/
theorem BQ_two_mul_le_uncond_even {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 2) (hg : 1 ≤ g) (hsf : Squarefree D)
    (s : ℕ) (hs : 1 ≤ s) :
    ‖BQ (chiResC D) (2 * s)‖ ≤ (3 * g + 4 : ℝ) * (Fintype.card F : ℝ) ^ s := by
  classical
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  have hev : Even d := ⟨g + 1, by omega⟩
  have hk : ringChar F ≠ 2 := by
    rw [ringChar.eq (R := F) p]
    exact hp2
  obtain ⟨u, -, hcop, hchi⟩ := exists_witness_etaQ hev hD hd hd0 hsf hk
  have hvan : ∀ n, d ≤ n → AQ (chiResC D) n = 0 :=
    fun n hn => AQ_chiResC_eq_zero_of_witness hev hD hd hd0 hcop hchi hn
  have hpos : 0 < D.natDegree := by rw [hd]; omega
  -- 根结构：一个根 1，其余 2g 个模长 √q
  have hb := forall_mem_roots_le_sqrt (norm_alphaFam_le_sqrt_uncond_even hp2 hD hd hdg hg hsf)
  have hroot : (1 : ℂ) ∈ (RPoly D d).roots := by
    rw [Polynomial.mem_roots (monic_RPoly hd1).ne_zero, Polynomial.IsRoot.def]
    exact eval_one_RPoly_eq_zero hp2 hD hd hd0 hev hsf
  set t : Multiset ℂ := (RPoly D d).roots.erase 1 with htdef
  have hs_eq : (RPoly D d).roots = 1 ::ₘ t := (Multiset.cons_erase hroot).symm
  have htcard : t.card = 2 * g := by
    have h1 : (RPoly D d).roots.card = d - 1 := card_roots_RPoly hd1
    have h2 : (RPoly D d).roots.card = t.card + 1 := by rw [hs_eq, Multiset.card_cons]
    have h3 : d - 1 = 2 * g + 1 := by rw [hdg]; omega
    omega
  have hsq : ∀ a ∈ t, ‖a‖ = Real.sqrt (Fintype.card F) :=
    norm_alphaFam_eq_sqrt_even hp2 hD hd hdg hsf hb
  -- Newton 幂和
  have hsum : ((RPoly D d).roots.map fun a => a ^ (2 * s)).sum
      = -BQ (chiResC D) (2 * s) := by
    have h := sum_pow_roots_gen hpos hvan hd1 (2 * s - 1)
    have h2 : 2 * s - 1 + 1 = 2 * s := Nat.sub_add_cancel (by omega : 1 ≤ 2 * s)
    rw [h2] at h
    exact h
  -- 底数 ≥ 1
  have hps : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ s := by
    have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
      have := Fintype.one_lt_card (α := F)
      exact_mod_cast this.le
    have h : ∀ n : ℕ, (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ k ih =>
          rw [pow_succ]
          nlinarith
    exact h s
  calc ‖BQ (chiResC D) (2 * s)‖
      = ‖((RPoly D d).roots.map fun a => a ^ (2 * s)).sum‖ := by
        rw [hsum, norm_neg]
    _ ≤ ((RPoly D d).roots.map fun a => ‖a‖ ^ (2 * s)).sum := by
        have h1 : ((RPoly D d).roots.map fun a => a ^ (2 * s)).map norm
            = (RPoly D d).roots.map fun a => ‖a‖ ^ (2 * s) := by
          rw [Multiset.map_map]
          congr 1
          funext a
          simp only [Function.comp_apply, norm_pow]
        rw [← h1]
        exact norm_multiset_sum_le _
    _ = 1 + (t.map fun a => ‖a‖ ^ (2 * s)).sum := by
        rw [hs_eq, Multiset.map_cons, Multiset.sum_cons]
        simp only [norm_one, one_pow, id_eq]
    _ = 1 + (t.map fun _ => (Fintype.card F : ℝ) ^ s).sum := by
        have hmap : t.map (fun a => ‖a‖ ^ (2 * s))
            = t.map (fun _ => (Fintype.card F : ℝ) ^ s) := by
          refine Multiset.map_congr rfl ?_
          intro a ha
          rw [hsq a ha, pow_mul, Real.sq_sqrt (by positivity)]
        rw [hmap]
    _ = 1 + (t.card : ℝ) * (Fintype.card F : ℝ) ^ s := by
        rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    _ = 1 + 2 * g * (Fintype.card F : ℝ) ^ s := by
        rw [htcard]
        push_cast
        ring
    _ ≤ (3 * g + 4 : ℝ) * (Fintype.card F : ℝ) ^ s := by
        push_cast
        nlinarith

end FormalDerivativeRiemann
