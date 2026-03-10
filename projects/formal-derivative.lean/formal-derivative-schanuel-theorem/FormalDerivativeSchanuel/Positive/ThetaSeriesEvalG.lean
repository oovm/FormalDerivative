import FormalDerivativeSchanuel.Positive.CarlitzLogBeta

/-!
# `t`-级数在 `θ` 处的求值层（25 号 · 判据无条件化 · 下降层的基础）

`L_β` 层已经定义 `L_β(t) = log_C(βt)`，并以 `logBetaEvalG β = log_C(βθ)` 登记其「值」。
本块把这一步升级为真正的**级数求值**：对 `f ∈ k∞[[t]]` 定义

`evalThetaG f = Σ_n [t^n]f · θ^n ∈ k∞`，

并证明 `evalThetaG (L_β) = logBetaEvalG β`，即 `L_β` 级数在 `t = θ` 的求值确实是
`log_C(βθ)`。这是 Papanikolas 短证明「下降层」里把函数关系专门化到 `t = θ` 的最小接口。

* `evalThetaG` 的定义与线性（`zero`、`C`、`X`、`add`）；
* 支撑重排：`L_β` 只在 `q` 幂次处有非零系数，`Σ_n` 沿 `n = q^k` 重排为 `Σ_k`；
* **桥接** `evalThetaG_logBetaSeriesG`：`L_β(θ) = log_C(βθ)`（以及 `β = 1` 的
  `logCarlitzSeries` 版本）；
* 二元实例：`evalThetaG (L_{u²}) = λ₁`、`evalThetaG (L_{uw}) = λ₂`。

注意：`evalThetaG` 在不可和时取 `0`，且**不是单射**（`t − θ` 的求值为零）；下降层所需的
「点值关系提升为函数关系」不是求值层的推论，而是 ABP 提升判据的内容。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

variable (F : Type*) [Field F] [Fintype F]

/-! ## 定义与基本运算 -/

/-- `t`-级数在 `θ` 处的求值：`f(θ) = Σ_n [t^n]f · θ^n`（不可和时取 `0`）。 -/
noncomputable def evalThetaG (f : PowerSeries (LaurentSeries F)) : LaurentSeries F :=
  ∑' n : ℕ, PowerSeries.coeff n f * (thetaG F) ^ n

@[simp]
theorem evalThetaG_zero : evalThetaG F 0 = 0 := by
  simp [evalThetaG]

/-- 常值级数的求值。 -/
theorem evalThetaG_C (a : LaurentSeries F) :
    evalThetaG F (PowerSeries.C a) = a := by
  rw [evalThetaG, tsum_eq_single 0]
  · rw [PowerSeries.coeff_C, if_pos rfl, pow_zero, mul_one]
  · intro b hb
    rw [PowerSeries.coeff_C, if_neg hb, zero_mul]

/-- `X` 的求值。 -/
theorem evalThetaG_X : evalThetaG F (PowerSeries.X) = thetaG F := by
  rw [evalThetaG, tsum_eq_single 1]
  · rw [PowerSeries.coeff_X, if_pos rfl, one_mul, pow_one]
  · intro b hb
    rw [PowerSeries.coeff_X, if_neg hb, zero_mul]

/-- 求值对加法线性（两项均可和时）。 -/
theorem evalThetaG_add {f g : PowerSeries (LaurentSeries F)}
    (hf : Summable fun n => PowerSeries.coeff n f * (thetaG F) ^ n)
    (hg : Summable fun n => PowerSeries.coeff n g * (thetaG F) ^ n) :
    evalThetaG F (f + g) = evalThetaG F f + evalThetaG F g := by
  rw [evalThetaG, evalThetaG, evalThetaG, ← Summable.tsum_add hf hg]
  refine tsum_congr fun n => ?_
  rw [map_add, add_mul]

/-- 求值与常系数乘法相容：`(a·f)(θ) = a·f(θ)`。 -/
theorem evalThetaG_C_mul (a : LaurentSeries F) (f : PowerSeries (LaurentSeries F)) :
    evalThetaG F (PowerSeries.C a * f) = a * evalThetaG F f := by
  rw [evalThetaG, evalThetaG, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_C_mul]
  ring

/-- 求值对乘法相容（Cauchy 乘积；两层均可和时）。 -/
theorem evalThetaG_mul {f g : PowerSeries (LaurentSeries F)}
    (hf : Summable fun n => PowerSeries.coeff n f * (thetaG F) ^ n)
    (hg : Summable fun n => PowerSeries.coeff n g * (thetaG F) ^ n)
    (hfg : Summable fun p : ℕ × ℕ =>
      (PowerSeries.coeff p.1 f * (thetaG F) ^ p.1)
        * (PowerSeries.coeff p.2 g * (thetaG F) ^ p.2)) :
    evalThetaG F (f * g) = evalThetaG F f * evalThetaG F g := by
  rw [evalThetaG, evalThetaG, evalThetaG,
    Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hf hg hfg]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hn : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hn, pow_add]
  ring

/-! ## 求值与线性运算 -/

/-- **乘以 `X^d` 的移位相容**：`(t^d·f)(θ) = θ^d·f(θ)`（`f(θ)` 可和时）。 -/
theorem evalThetaG_X_pow_mul (d : ℕ) (f : PowerSeries (LaurentSeries F))
    (hf : Summable fun n => PowerSeries.coeff n f * (thetaG F) ^ n) :
    evalThetaG F (PowerSeries.X ^ d * f) = (thetaG F) ^ d * evalThetaG F f := by
  rw [evalThetaG, evalThetaG]
  set g : ℕ → LaurentSeries F :=
    fun n => PowerSeries.coeff n (PowerSeries.X ^ d * f) * (thetaG F) ^ n with hg
  -- `g` 在 `d` 以下为零
  have hzero : ∀ i < d, g i = 0 := by
    intro i hi
    rw [hg]
    simp only
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega), zero_mul]
  -- 移位后的家族是 `c_m θ^m` 乘以 `θ^d`
  have hshift_fun : (fun m => g (m + d))
      = fun m => (PowerSeries.coeff m f * (thetaG F) ^ m) * (thetaG F) ^ d := by
    funext m
    rw [hg]
    simp only
    rw [PowerSeries.coeff_X_pow_mul, pow_add]
    ring
  have hshift_summable : Summable fun m => g (m + d) := by
    rw [hshift_fun]
    exact hf.mul_right _
  have hshift_tsum : (∑' m, g (m + d))
      = (∑' m, PowerSeries.coeff m f * (thetaG F) ^ m) * (thetaG F) ^ d := by
    rw [hshift_fun]
    exact Summable.tsum_mul_right _ hf
  -- 用 `hasSum_nat_add_iff'` 还原
  have hgsum : HasSum g ((∑' m, PowerSeries.coeff m f * (thetaG F) ^ m)
      * (thetaG F) ^ d) := by
    have hlhs : HasSum (fun n => g (n + d))
        ((∑' m, PowerSeries.coeff m f * (thetaG F) ^ m) * (thetaG F) ^ d
          - ∑ i ∈ Finset.range d, g i) := by
      have hpartial : (∑ i ∈ Finset.range d, g i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => hzero i ?_
        simpa using hi
      rw [hpartial, sub_zero]
      have hmain := hshift_summable.hasSum
      rwa [hshift_tsum] at hmain
    exact (hasSum_nat_add_iff' (G := LaurentSeries F)
      (g := (∑' m, PowerSeries.coeff m f * (thetaG F) ^ m) * (thetaG F) ^ d)
      (f := g) d).mp hlhs
  change (∑' n, g n) = (thetaG F) ^ d * ∑' m,
    PowerSeries.coeff m f * (thetaG F) ^ m
  rw [hgsum.tsum_eq, mul_comm]

/-- 有限和求值族的可和性。 -/
theorem summable_finset_sum_evalThetaG {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries (LaurentSeries F))
    (hf : ∀ i ∈ s, Summable fun n =>
      PowerSeries.coeff n (f i) * (thetaG F) ^ n) :
    Summable fun n => PowerSeries.coeff n (∑ i ∈ s, f i) * (thetaG F) ^ n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using summable_zero (α := LaurentSeries F)
  | insert a s ha ih =>
    have ha' : Summable fun n =>
        PowerSeries.coeff n (f a) * (thetaG F) ^ n :=
      hf a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, Summable fun n =>
        PowerSeries.coeff n (f i) * (thetaG F) ^ n :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha]
    refine (ha'.add (ih hs')).congr fun n => ?_
    rw [map_add, add_mul]

/-- 求值对有限和线性。 -/
theorem evalThetaG_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries (LaurentSeries F))
    (hf : ∀ i ∈ s, Summable fun n =>
      PowerSeries.coeff n (f i) * (thetaG F) ^ n) :
    evalThetaG F (∑ i ∈ s, f i) = ∑ i ∈ s, evalThetaG F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalThetaG_zero]
  | insert a s ha ih =>
    have ha' : Summable fun n =>
        PowerSeries.coeff n (f a) * (thetaG F) ^ n :=
      hf a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, Summable fun n =>
        PowerSeries.coeff n (f i) * (thetaG F) ^ n :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [evalThetaG_add F ha' (summable_finset_sum_evalThetaG F s f hs')]
    rw [ih hs']

/-- `X^d·f` 的求值族可和（由 `f` 的求值族可和）。 -/
theorem summable_evalThetaG_X_pow_mul (d : ℕ) (f : PowerSeries (LaurentSeries F))
    (hf : Summable fun n => PowerSeries.coeff n f * (thetaG F) ^ n) :
    Summable fun n => PowerSeries.coeff n (PowerSeries.X ^ d * f) * (thetaG F) ^ n := by
  rw [← summable_nat_add_iff d]
  refine (hf.mul_right ((thetaG F) ^ d)).congr fun n => ?_
  rw [PowerSeries.coeff_X_pow_mul, pow_add]
  ring

/-- 多项式作为幂级数的系数展开。 -/
theorem coe_polynomial_eq_sum (p : Polynomial (LaurentSeries F)) :
    ((p : PowerSeries (LaurentSeries F)))
      = ∑ n ∈ p.support, PowerSeries.C (p.coeff n) * PowerSeries.X ^ n := by
  conv_lhs => rw [← Polynomial.sum_C_mul_X_pow_eq p]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

/-- 乘以多项式的求值族可和（由 `f` 的求值族可和）。 -/
theorem summable_evalThetaG_coe_mul_polynomial (p : Polynomial (LaurentSeries F))
    (f : PowerSeries (LaurentSeries F))
    (hf : Summable fun n => PowerSeries.coeff n f * (thetaG F) ^ n) :
    Summable fun n => PowerSeries.coeff n ((p : PowerSeries (LaurentSeries F)) * f)
      * (thetaG F) ^ n := by
  classical
  have hprod : ((p : PowerSeries (LaurentSeries F)) * f)
      = ∑ n ∈ p.support, PowerSeries.C (p.coeff n) * (PowerSeries.X ^ n * f) := by
    rw [coe_polynomial_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_assoc]
  have hterm : ∀ n ∈ p.support, Summable fun m => PowerSeries.coeff m
      (PowerSeries.C (p.coeff n) * (PowerSeries.X ^ n * f)) * (thetaG F) ^ m := by
    intro n _
    refine ((summable_evalThetaG_X_pow_mul F n f hf).mul_left (p.coeff n)).congr
      fun m => ?_
    rw [PowerSeries.coeff_C_mul]
    ring
  rw [hprod]
  exact summable_finset_sum_evalThetaG F p.support _ hterm

/-- **乘以多项式级数的求值**：`(p(t)·f)(θ) = p(θ)·f(θ)`（`f(θ)` 可和时）。 -/
theorem evalThetaG_coe_mul_polynomial (p : Polynomial (LaurentSeries F))
    (f : PowerSeries (LaurentSeries F))
    (hf : Summable fun n => PowerSeries.coeff n f * (thetaG F) ^ n) :
    evalThetaG F ((p : PowerSeries (LaurentSeries F)) * f)
      = p.eval (thetaG F) * evalThetaG F f := by
  classical
  have hprod : ((p : PowerSeries (LaurentSeries F)) * f)
      = ∑ n ∈ p.support, PowerSeries.C (p.coeff n) * (PowerSeries.X ^ n * f) := by
    rw [coe_polynomial_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_assoc]
  have hterm : ∀ n ∈ p.support, Summable fun m => PowerSeries.coeff m
      (PowerSeries.C (p.coeff n) * (PowerSeries.X ^ n * f)) * (thetaG F) ^ m := by
    intro n _
    refine ((summable_evalThetaG_X_pow_mul F n f hf).mul_left (p.coeff n)).congr
      fun m => ?_
    rw [PowerSeries.coeff_C_mul]
    ring
  rw [hprod, evalThetaG_finset_sum F p.support _ hterm]
  have hterm_eval : ∀ n ∈ p.support,
      evalThetaG F (PowerSeries.C (p.coeff n) * (PowerSeries.X ^ n * f))
        = p.coeff n * ((thetaG F) ^ n * evalThetaG F f) := by
    intro n _
    rw [evalThetaG_C_mul, evalThetaG_X_pow_mul F n f hf]
  rw [Finset.sum_congr rfl hterm_eval]
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-! ## `q` 幂次支撑的重排 -/

/-- **`q` 幂次支撑的重排（`HasSum` 版）**：若 `f` 只在 `q` 幂次处可能非零，
则沿 `k ↦ q^k` 重排不改变和。 -/
theorem hasSum_iff_hasSum_pow_card {f : ℕ → LaurentSeries F} {a : LaurentSeries F}
    (hf : ∀ n, (∀ k, n ≠ Fintype.card F ^ k) → f n = 0) :
    HasSum f a ↔ HasSum (fun k => f (Fintype.card F ^ k)) a := by
  classical
  have he : Function.Injective fun k : ℕ => Fintype.card F ^ k :=
    Nat.pow_right_injective (two_le_card F)
  have hfext : f = Function.extend (fun k : ℕ => Fintype.card F ^ k)
      (fun k => f (Fintype.card F ^ k)) 0 := by
    funext n
    by_cases hn : n ∈ Set.range fun k : ℕ => Fintype.card F ^ k
    · obtain ⟨k, rfl⟩ := hn
      rw [Function.Injective.extend_apply he _ (0 : ℕ → LaurentSeries F) k]
    · have hnr : ∀ k, n ≠ Fintype.card F ^ k := fun k hk => hn ⟨k, hk.symm⟩
      rw [hf n hnr,
        Function.extend_apply' (f := fun k : ℕ => Fintype.card F ^ k) _
          (0 : ℕ → LaurentSeries F) n (by rintro ⟨k, hk⟩; exact hn ⟨k, hk⟩)]
      simp
  have hmain : HasSum (Function.extend (fun k : ℕ => Fintype.card F ^ k)
      (fun k => f (Fintype.card F ^ k)) (0 : ℕ → LaurentSeries F)) a
      ↔ HasSum (fun k => f (Fintype.card F ^ k)) a :=
    hasSum_extend_zero (f := fun k => f (Fintype.card F ^ k))
      (g := fun k : ℕ => Fintype.card F ^ k) (a := a) he
  have hsimp : (fun k : ℕ => Function.extend (fun k : ℕ => Fintype.card F ^ k)
      (fun k => f (Fintype.card F ^ k)) (0 : ℕ → LaurentSeries F) (Fintype.card F ^ k))
      = fun k => f (Fintype.card F ^ k) := by
    funext k
    exact Function.Injective.extend_apply he _ (0 : ℕ → LaurentSeries F) k
  rw [hfext, hsimp]
  exact hmain

/-- `q` 幂次支撑的 `tsum` 重排（不可和时两侧均取 `0`）。 -/
theorem tsum_eq_tsum_pow_card {f : ℕ → LaurentSeries F}
    (hf : ∀ n, (∀ k, n ≠ Fintype.card F ^ k) → f n = 0) :
    (∑' n, f n) = ∑' k, f (Fintype.card F ^ k) := by
  by_cases hs : Summable fun k => f (Fintype.card F ^ k)
  · exact ((hasSum_iff_hasSum_pow_card F hf).mpr hs.hasSum).tsum_eq
  · have hnf : ¬ Summable f :=
      fun h => hs ((hasSum_iff_hasSum_pow_card F hf).mp h.hasSum).summable
    rw [tsum_eq_zero_of_not_summable hnf, tsum_eq_zero_of_not_summable hs]

/-- `q` 幂次支撑家族的可和性重排。 -/
theorem summable_iff_summable_pow_card {f : ℕ → LaurentSeries F}
    (hf : ∀ n, (∀ k, n ≠ Fintype.card F ^ k) → f n = 0) :
    Summable f ↔ Summable fun k => f (Fintype.card F ^ k) :=
  ⟨fun h => ((hasSum_iff_hasSum_pow_card F hf).mp h.hasSum).summable,
    fun h => ((hasSum_iff_hasSum_pow_card F hf).mpr h.hasSum).summable⟩

/-! ## `L_β` 求值族的可和性 -/

/-- `L_β` 求值族的可和性等价于 `log_C` 在 `βθ` 处级数的可和性。 -/
theorem summable_evalThetaG_logBetaSeriesG_iff (β : LaurentSeries F) :
    Summable (fun n => PowerSeries.coeff n (logBetaSeriesG F β) * (thetaG F) ^ n)
      ↔ Summable (fun k =>
        (β * thetaG F) ^ (Fintype.card F ^ k) * (carlitzLGen F k)⁻¹) := by
  rw [summable_iff_summable_pow_card F (f := fun n =>
    PowerSeries.coeff n (logBetaSeriesG F β) * (thetaG F) ^ n) ?_]
  · have hfun : (fun k => PowerSeries.coeff (Fintype.card F ^ k) (logBetaSeriesG F β)
        * (thetaG F) ^ (Fintype.card F ^ k))
        = fun k => (β * thetaG F) ^ (Fintype.card F ^ k) * (carlitzLGen F k)⁻¹ := by
      funext k
      rw [coeff_logBetaSeriesG_pow, mul_pow]
      ring
    rw [hfun]
  · intro n hn
    rw [coeff_logBetaSeriesG_not_pow F β n hn, zero_mul]

/-- 二元实例 `L_{u²}` 的求值族可和（`βθ = u`，`v(u) = exp(−1) ≤ exp 1`）。 -/
theorem summable_evalThetaG_logBetaSeriesG_uG_sq :
    Summable (fun n =>
      PowerSeries.coeff n (logBetaSeriesG F ((uG F) ^ 2)) * (thetaG F) ^ n) := by
  rw [summable_evalThetaG_logBetaSeriesG_iff]
  have h : (uG F) ^ 2 * thetaG F = uG F := by
    rw [pow_two, mul_assoc, mul_comm (uG F) (thetaG F), thetaG_mul_uG, mul_one]
  rw [h]
  exact summable_logCarlitzEval F (z := uG F) (m := -1) (v_uG_eq F) (by norm_num)

/-- 二元实例 `L_{uw}` 的求值族可和（`βθ = w`，`v(w) = exp(−1) ≤ exp 1`）。 -/
theorem summable_evalThetaG_logBetaSeriesG_uG_mul_wG :
    Summable (fun n => PowerSeries.coeff n
      (logBetaSeriesG F (uG F * wG (F := F))) * (thetaG F) ^ n) := by
  rw [summable_evalThetaG_logBetaSeriesG_iff]
  have h : uG F * wG (F := F) * thetaG F = wG (F := F) := by
    rw [mul_assoc, mul_comm (wG (F := F)) (thetaG F), ← mul_assoc,
      mul_comm (uG F) (thetaG F), thetaG_mul_uG, one_mul]
  rw [h]
  exact summable_logCarlitzEval F (z := wG (F := F)) (m := -1) (v_wG_eq F) (by norm_num)

/-! ## `L_β` 级数在 `θ` 处的求值 -/

/-- **`L_β` 级数的求值桥接**：`Σ_n [t^n]L_β · θ^n = log_C(βθ)`。

`L_β` 只在 `t^{q^k}` 处有非零系数 `β^{q^k}/L_k`，故左端沿 `k ↦ q^k` 重排：
`Σ_k β^{q^k}θ^{q^k}/L_k = Σ_k (βθ)^{q^k}/L_k = log_C(βθ)`。 -/
theorem evalThetaG_logBetaSeriesG (β : LaurentSeries F) :
    evalThetaG F (logBetaSeriesG F β) = logBetaEvalG F β := by
  rw [evalThetaG, logBetaEvalG, logCarlitzEval,
    tsum_eq_tsum_pow_card F (f := fun n =>
      PowerSeries.coeff n (logBetaSeriesG F β) * (thetaG F) ^ n) ?_]
  · refine tsum_congr fun k => ?_
    rw [coeff_logBetaSeriesG_pow, mul_pow]
    ring
  · intro n hn
    rw [coeff_logBetaSeriesG_not_pow F β n hn, zero_mul]

/-- `β = 1` 的桥接：Carlitz 对数级数在 `θ` 处的求值就是 `log_C(θ)`。 -/
theorem evalThetaG_logCarlitzSeries :
    evalThetaG F (logCarlitzSeries F) = logCarlitzEval F (thetaG F) := by
  rw [← logBetaSeriesG_one, evalThetaG_logBetaSeriesG, logBetaEvalG, one_mul]

/-- **函数方程在求值层的体现**：`(L_β ∘ G_β)(θ) = θ·L_β(θ)`。 -/
theorem evalThetaG_subst_thetaAddPowBeta (p f : ℕ) [Fact (Nat.Prime p)]
    [CharP F p] (hcard : Fintype.card F = p ^ f) (β : LaurentSeries F) :
    evalThetaG F (PowerSeries.subst (thetaAddPowBeta F β) (logBetaSeriesG F β))
      = thetaG F * evalThetaG F (logBetaSeriesG F β) := by
  rw [subst_thetaAddPowBeta_logBetaSeriesG F p f hcard β, evalThetaG_C_mul]

/-- 函数方程求值层的数值形式：`(L_β ∘ G_β)(θ) = θ·log_C(βθ)`。 -/
theorem evalThetaG_subst_thetaAddPowBeta_eq (p f : ℕ) [Fact (Nat.Prime p)]
    [CharP F p] (hcard : Fintype.card F = p ^ f) (β : LaurentSeries F) :
    evalThetaG F (PowerSeries.subst (thetaAddPowBeta F β) (logBetaSeriesG F β))
      = thetaG F * logBetaEvalG F β := by
  rw [evalThetaG_subst_thetaAddPowBeta F p f hcard β, evalThetaG_logBetaSeriesG]

/-! ## 函数层线性关系在 `θ` 处专门化 -/

/-- **常系数线性关系专门化**：若 `Σ c_i·L_{β_i} = 0` 作为 `t`-级数恒成立，且各
`L_{β_i}` 在 `θ` 处可和，则取值给出 `Σ c_i·log_C(β_iθ) = 0`。 -/
theorem evalThetaG_linear_relation {m : ℕ}
    (β : Fin m → LaurentSeries F) (c : Fin m → LaurentSeries F)
    (hrel : (∑ i, PowerSeries.C (c i) * logBetaSeriesG F (β i)) = 0)
    (hsum : ∀ i, Summable fun n =>
      PowerSeries.coeff n (logBetaSeriesG F (β i)) * (thetaG F) ^ n) :
    (∑ i, c i * logBetaEvalG F (β i)) = 0 := by
  have hsum' : ∀ i, Summable fun n => PowerSeries.coeff n
      (PowerSeries.C (c i) * logBetaSeriesG F (β i)) * (thetaG F) ^ n := by
    intro i
    refine ((hsum i).mul_left (c i)).congr fun n => ?_
    rw [PowerSeries.coeff_C_mul]
    ring
  have h1 : evalThetaG F (∑ i, PowerSeries.C (c i) * logBetaSeriesG F (β i))
      = ∑ i, c i * logBetaEvalG F (β i) := by
    rw [evalThetaG_finset_sum F Finset.univ _ (fun i _ => hsum' i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalThetaG_C_mul, evalThetaG_logBetaSeriesG]
  rw [hrel, evalThetaG_zero] at h1
  exact h1.symm

/-- **多项式系数线性关系专门化**：若 `Σ p_i(t)·L_{β_i} = 0` 作为 `t`-级数恒成立，
且各 `L_{β_i}` 在 `θ` 处可和，则取值给出 `Σ p_i(θ)·log_C(β_iθ) = 0`。 -/
theorem evalThetaG_linear_relation_polynomial {m : ℕ}
    (β : Fin m → LaurentSeries F) (p : Fin m → Polynomial (LaurentSeries F))
    (hrel : (∑ i, (p i : PowerSeries (LaurentSeries F)) * logBetaSeriesG F (β i)) = 0)
    (hsum : ∀ i, Summable fun n =>
      PowerSeries.coeff n (logBetaSeriesG F (β i)) * (thetaG F) ^ n) :
    (∑ i, (p i).eval (thetaG F) * logBetaEvalG F (β i)) = 0 := by
  have hsum' : ∀ i, Summable fun n => PowerSeries.coeff n
      ((p i : PowerSeries (LaurentSeries F)) * logBetaSeriesG F (β i))
        * (thetaG F) ^ n :=
    fun i => summable_evalThetaG_coe_mul_polynomial F (p i) _ (hsum i)
  have h1 : evalThetaG F (∑ i, (p i : PowerSeries (LaurentSeries F))
        * logBetaSeriesG F (β i))
      = ∑ i, (p i).eval (thetaG F) * logBetaEvalG F (β i) := by
    rw [evalThetaG_finset_sum F Finset.univ _ (fun i _ => hsum' i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalThetaG_coe_mul_polynomial F (p i) _ (hsum i), evalThetaG_logBetaSeriesG]
  rw [hrel, evalThetaG_zero] at h1
  exact h1.symm

/-! ## 二元实例的级数值 -/

/-- `L_{u²}` 在 `θ` 处的求值就是 `λ₁`。 -/
theorem evalThetaG_logBetaSeriesG_uG_sq :
    evalThetaG F (logBetaSeriesG F ((uG F) ^ 2)) = lamG₁ F := by
  rw [evalThetaG_logBetaSeriesG, logBetaEvalG_uG_sq]

/-- `L_{uw}` 在 `θ` 处的求值就是 `λ₂`。 -/
theorem evalThetaG_logBetaSeriesG_uG_mul_wG :
    evalThetaG F (logBetaSeriesG F (uG F * wG (F := F))) = lamG₂ F := by
  rw [evalThetaG_logBetaSeriesG, logBetaEvalG_uG_mul_wG]

end OmegaGen
end Positive
end FormalDerivativeSchanuel
