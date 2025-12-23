import FormalDerivativeSchanuel.Positive.CarlitzComposeEval
import FormalDerivativeSchanuel.Positive.CarlitzBallScaling

/-!
# Carlitz 指数与对数在闭球上的互逆（25 号 · 下一层·复合逆的解析层）

在 `k∞ = F((u))`、`q = p^f = #F` 上把形式复合恒等式 `L.subst E = X`
升级为解析求值恒等式。

* **双和展开**：`log_C(e_C z) = Σ_j Σ_i L_j⁻¹·(D_i⁻¹)^{q^j}·z^{q^{i+j}}`
  （每项先对 `e_C z` 取 `q^j` 次幂，用 `tsum_pow_prime_pow` 展开）；
* **联合可和**：`v z = exp m`、`m ≤ −1` 时逐项
  `v = exp((m−i)q^{i+j} − geomSum j) ≤ exp(−q^{i+j})`，故按 `cofinite` 准则可和；
* **对角重排**：交换双重和并按 `i + j = n` 分层，内层有限和
  `Σ_{j≤n} L_j⁻¹(D_{n−j}⁻¹)^{q^j} = δ_{n0}` 由形式复合恒等式的系数形式给出，
  于是 `log_C(e_C z) = z`（`v z ≤ exp(−1)`）；
* **闭球延拓**：`z = θ²w`（`v w = v z − 2 ≤ −1`），两次使用
  `H(θu) = θH(u)` 得 `H(z) = z`（`v z ≤ exp 1`）；
* **右逆**：由 `log_C` 在闭球上单射，从 `log_C(e_C(log_C z)) = log_C z`
  得 `e_C(log_C z) = z`。

这样 `e_C` 与 `log_C` 在闭球 `v ≤ exp 1` 上互为逆映射。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-! ## 估值判据（任意滤子） -/

/-- **估值判据（任意滤子）**：若 `v ∘ f → 0`，则 `f → 0`。

`OmegaLimit.tendsto_zero_of_valuation_tendsto` 的任意滤子版本（供 `cofinite` 使用）。 -/
theorem tendsto_zero_of_valuation_tendsto_filter {L : Type*} [Field L]
    [Valued L (WithZero (Multiplicative ℤ))] {α : Type*} {l : Filter α} {f : α → L}
    (h : Tendsto (fun x => Valued.v (f x)) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  rw [(Valued.hasBasis_nhds_zero L (WithZero (Multiplicative ℤ))).tendsto_right_iff]
  rintro γ -
  have hne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠
      (0 : WithZero (Multiplicative ℤ)) := by
    intro h0
    exact γ.ne_zero
      (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective (by simpa using h0))
  obtain ⟨k, hk⟩ : ∃ k : ℤ,
      WithZero.exp k = MonoidWithZeroHom.ValueGroup₀.embedding γ.1 :=
    ⟨WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1), WithZero.exp_log hne⟩
  have h' := (WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff.mp h
  filter_upwards [h' (WithZero.exp k) (fun h => WithZero.exp_ne_zero h)] with x hx
  exact (Valuation.restrict_lt_iff_lt_embedding
    (v := (Valued.v : Valuation L (WithZero (Multiplicative ℤ))))
    (x := f x) (g := γ.1)).mpr (by rw [← hk]; exact hx)

/-! ## 双和项及其赋值 -/

/-- 双和项 `L_j⁻¹·(D_i⁻¹)^{q^j}·z^{q^{i+j}}`。 -/
noncomputable def composeTerm (z : LaurentSeries F) (i j : ℕ) : LaurentSeries F :=
  (carlitzLGen F j)⁻¹
    * ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) i)⁻¹) ^ (Fintype.card F ^ j)
    * z ^ (Fintype.card F ^ (i + j))

/-- **双和项的赋值**：`v = exp((m−i)q^{i+j} − geomSum j)`（`v z = exp m`）。 -/
theorem v_composeTerm {z : LaurentSeries F} {m : ℤ}
    (hm : Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ))) (i j : ℕ) :
    Valued.v (composeTerm F z i j)
      = WithZero.exp (((m - (i : ℤ)) * ((Fintype.card F ^ (i + j) : ℕ) : ℤ))
          - ((geomSum F j : ℕ) : ℤ)) := by
  have hL : Valued.v ((carlitzLGen F j)⁻¹)
      = WithZero.exp (-((geomSum F j : ℕ) : ℤ)) := by
    rw [map_inv₀, v_carlitzLGen, ← WithZero.exp_neg]
  have hD : Valued.v (((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) i)⁻¹)
        ^ (Fintype.card F ^ j))
      = WithZero.exp (-((i : ℤ) * ((Fintype.card F ^ i : ℕ) : ℤ)
          * ((Fintype.card F ^ j : ℕ) : ℤ))) := by
    rw [map_pow, map_inv₀, v_carlitzDGen, ← WithZero.exp_neg, ← WithZero.exp_nsmul,
      nsmul_eq_mul]
    congr 1
    ring
  have hZ : Valued.v (z ^ (Fintype.card F ^ (i + j)))
      = WithZero.exp (m * ((Fintype.card F ^ (i + j) : ℕ) : ℤ)) := by
    rw [map_pow, hm, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_comm]
  rw [composeTerm, Valuation.map_mul, Valuation.map_mul, hL, hD, hZ,
    withZero_exp_mul, withZero_exp_mul]
  congr 1
  push_cast
  rw [pow_add]
  ring

/-- **双和项的赋值上界**：`m ≤ −1` 时 `v ≤ exp(−q^{i+j})`。 -/
theorem v_composeTerm_le {z : LaurentSeries F} {m : ℤ}
    (hm : Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ))) (hm1 : m ≤ -1)
    (i j : ℕ) :
    Valued.v (composeTerm F z i j)
      ≤ WithZero.exp (-(((Fintype.card F ^ (i + j) : ℕ) : ℤ))) := by
  rw [v_composeTerm F hm i j, WithZero.exp_le_exp]
  have hgeom : (0 : ℤ) ≤ ((geomSum F j : ℕ) : ℤ) := by positivity
  have hqpos : (0 : ℤ) ≤ ((Fintype.card F ^ (i + j) : ℕ) : ℤ) := by positivity
  have hmi : (m - (i : ℤ)) ≤ -1 := by
    have hi : (0 : ℤ) ≤ (i : ℤ) := by positivity
    linarith
  have hmul : (m - (i : ℤ)) * ((Fintype.card F ^ (i + j) : ℕ) : ℤ)
      ≤ -(((Fintype.card F ^ (i + j) : ℕ) : ℤ)) := by
    simpa using mul_le_mul_of_nonneg_right hmi hqpos
  linarith

/-! ## 双重族的可和性 -/

/-- **联合可和性**：`v z = exp m`、`m ≤ −1` 时
`(i,j) ↦ L_j⁻¹(D_i⁻¹)^{q^j}z^{q^{i+j}}` 可和。 -/
theorem summable_composeTerm {z : LaurentSeries F} {m : ℤ}
    (hm : Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ))) (hm1 : m ≤ -1) :
    Summable (fun q : ℕ × ℕ => composeTerm F z q.1 q.2) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  apply tendsto_zero_of_valuation_tendsto_filter
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨K, hK⟩ : ∃ K : ℤ, g = (WithZero.exp K : WithZero (Multiplicative ℤ)) :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  rw [hK]
  by_cases hK0 : 0 ≤ K
  · -- `K ≥ 0` 时所有项都已足够小（`−q^{i+j} < 0 ≤ K`）
    exact Filter.Eventually.of_forall (fun q => by
      refine lt_of_le_of_lt (v_composeTerm_le F hm hm1 q.1 q.2) ?_
      rw [WithZero.exp_lt_exp]
      have hqpos : (0 : ℤ) < ((Fintype.card F ^ (q.1 + q.2) : ℕ) : ℤ) := by positivity
      linarith)
  · -- `K < 0` 时坏集含于 `{q | q.1 + q.2 ≤ (−K).toNat}`
    rw [Filter.eventually_cofinite]
    have hKneg : K < 0 := lt_of_not_ge hK0
    have hsub : {q : ℕ × ℕ | ¬ Valued.v (composeTerm F z q.1 q.2)
          < (WithZero.exp K : WithZero (Multiplicative ℤ))}
        ⊆ {q : ℕ × ℕ | q.1 + q.2 ≤ (-K).toNat} := by
      intro q hq
      have hle : (WithZero.exp K : WithZero (Multiplicative ℤ))
          ≤ Valued.v (composeTerm F z q.1 q.2) := le_of_not_gt hq
      have hle2 : (WithZero.exp K : WithZero (Multiplicative ℤ))
          ≤ WithZero.exp (-(((Fintype.card F ^ (q.1 + q.2) : ℕ) : ℤ))) :=
        le_trans hle (v_composeTerm_le F hm hm1 q.1 q.2)
      have hKle : K ≤ -(((Fintype.card F ^ (q.1 + q.2) : ℕ) : ℤ)) :=
        WithZero.exp_le_exp.mp hle2
      have hNq : ((q.1 + q.2 : ℕ) : ℤ)
          ≤ ((Fintype.card F ^ (q.1 + q.2) : ℕ) : ℤ) := by
        have hlt : q.1 + q.2 < 2 ^ (q.1 + q.2) := Nat.lt_two_pow_self
        have hpow : 2 ^ (q.1 + q.2) ≤ Fintype.card F ^ (q.1 + q.2) :=
          pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 2) (two_le_card F) _
        exact_mod_cast le_trans (le_of_lt hlt) hpow
      have htoNat : ((-K).toNat : ℤ) = -K :=
        Int.toNat_of_nonneg (by linarith)
      have hqle : ((Fintype.card F ^ (q.1 + q.2) : ℕ) : ℤ) ≤ -K := by linarith
      have hcast : ((q.1 + q.2 : ℕ) : ℤ) ≤ ((-K).toNat : ℤ) := by
        rw [htoNat]
        exact le_trans hNq hqle
      exact_mod_cast hcast
    have hfin_gen : ∀ B : ℕ, {q : ℕ × ℕ | q.1 + q.2 ≤ B}.Finite := by
      intro B
      exact Set.Finite.subset ((Set.finite_Iic B).prod (Set.finite_Iic B)) (by
        intro q hq
        change q.1 + q.2 ≤ B at hq
        simp only [Set.mem_prod, Set.mem_Iic]
        omega)
    exact Set.Finite.subset (hfin_gen _) hsub

/-! ## 解析左逆：`log_C(e_C z) = z`（`v z ≤ exp(−1)`） -/

/-- **`e_C z` 的 `q^j` 次幂展开**：`(e_C z)^{q^j} = Σ_i ((D_i⁻¹)z^{q^i})^{q^j}`。 -/
theorem expCarlitzEvalG_pow_card_pow (hcard : Fintype.card F = p ^ f)
    (z : LaurentSeries F) (j : ℕ) :
    (expCarlitzEvalG F z) ^ (Fintype.card F ^ j)
      = ∑' i, ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) i)⁻¹
          * z ^ (Fintype.card F ^ i)) ^ (Fintype.card F ^ j) := by
  have hqj : (Fintype.card F) ^ j = p ^ (f * j) := by
    rw [hcard, ← pow_mul]
  rw [show expCarlitzEvalG F z
      = ∑' i, (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) i)⁻¹
          * z ^ (Fintype.card F ^ i) from rfl, hqj]
  exact tsum_pow_prime_pow (F := F) (p := p)
    (fun i => (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) i)⁻¹
      * z ^ (Fintype.card F ^ i)) (summable_expCarlitzEvalG F z) (f * j)

/-- **逐项化归**：`((D_i⁻¹)z^{q^i})^{q^j}·L_j⁻¹ = L_j⁻¹(D_i⁻¹)^{q^j}z^{q^{i+j}}`。 -/
theorem pow_mul_inv_carlitzLGen (z : LaurentSeries F) (i j : ℕ) :
    ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) i)⁻¹
        * z ^ (Fintype.card F ^ i)) ^ (Fintype.card F ^ j)
      * (carlitzLGen F j)⁻¹
    = composeTerm F z i j := by
  rw [composeTerm, mul_pow, ← pow_mul, ← pow_add]
  ring

/-- **解析左逆（开球）**：`v z ≤ exp(−1)` 时 `log_C(e_C z) = z`。 -/
theorem logCarlitzEval_expCarlitzEvalG_eq_self (hf : 1 ≤ f)
    (hcard : Fintype.card F = p ^ f) {z : LaurentSeries F}
    (hz : Valued.v z ≤ WithZero.exp (-1)) :
    logCarlitzEval F (expCarlitzEvalG F z) = z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [expCarlitzEvalG_zero, logCarlitzEval_zero]
  · have hvne : Valued.v z ≠ 0 := by
      intro h0
      exact hz0 ((Valuation.zero_iff (Valued.v : Valuation (LaurentSeries F) _)).mp h0)
    obtain ⟨m, hm⟩ : ∃ m : ℤ,
        Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)) :=
      ⟨WithZero.log (Valued.v z), (WithZero.exp_log hvne).symm⟩
    have hm1 : m ≤ -1 := by
      have h' : (WithZero.exp m : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1) := hm ▸ hz
      exact WithZero.exp_le_exp.mp h'
    have hsum2D : Summable (fun q : ℕ × ℕ => composeTerm F z q.1 q.2) :=
      summable_composeTerm F hm hm1
    -- 第一步：`log_C(e_C z)` 写成双重和
    have hstep1 : logCarlitzEval F (expCarlitzEvalG F z)
        = ∑' j : ℕ, ∑' i : ℕ, composeTerm F z i j := by
      show (∑' j : ℕ, (expCarlitzEvalG F z) ^ (Fintype.card F ^ j)
          * (carlitzLGen F j)⁻¹)
        = ∑' j : ℕ, ∑' i : ℕ, composeTerm F z i j
      apply tsum_congr
      intro j
      rw [expCarlitzEvalG_pow_card_pow F p f hcard z j, ← tsum_mul_right]
      exact tsum_congr (fun i => pow_mul_inv_carlitzLGen F z i j)
    -- 第二步：对角分层，内层有限和为 `δ_{n0}`
    have hterm_fiber : ∀ (n j : ℕ), j ∈ Finset.range (n + 1) →
        composeTerm F z (n - j) j
          = ((carlitzLGen F j)⁻¹ *
              ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n - j))⁻¹)
                ^ (Fintype.card F ^ j)) * z ^ (Fintype.card F ^ n) := by
      intro n j hj
      rw [Finset.mem_range] at hj
      have hjn : j ≤ n := by omega
      rw [composeTerm, Nat.sub_add_cancel hjn]
    have hinner : ∀ n : ℕ,
        (∑ j ∈ Finset.range (n + 1), composeTerm F z (n - j) j)
          = (if n = 0 then 1 else 0) * z ^ (Fintype.card F ^ n) := by
      intro n
      calc (∑ j ∈ Finset.range (n + 1), composeTerm F z (n - j) j)
          = ∑ j ∈ Finset.range (n + 1),
              ((carlitzLGen F j)⁻¹ *
                ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n - j))⁻¹)
                  ^ (Fintype.card F ^ j)) * z ^ (Fintype.card F ^ n) :=
            Finset.sum_congr rfl (fun j hj => hterm_fiber n j hj)
        _ = (∑ j ∈ Finset.range (n + 1),
              (carlitzLGen F j)⁻¹ *
                ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) (n - j))⁻¹)
                  ^ (Fintype.card F ^ j)) * z ^ (Fintype.card F ^ n) := by
            rw [Finset.sum_mul]
        _ = (if n = 0 then 1 else 0) * z ^ (Fintype.card F ^ n) := by
            rw [hcard, sum_range_coeff_exp_log F p f hf hcard n]
    have hfinal : (∑' n : ℕ, (if n = 0 then 1 else 0) * z ^ (Fintype.card F ^ n))
        = z := by
      rw [tsum_eq_single 0 (fun n hn => by rw [ite_eq_right hn, zero_mul])]
      simp
    calc logCarlitzEval F (expCarlitzEvalG F z)
        = ∑' j : ℕ, ∑' i : ℕ, composeTerm F z i j := hstep1
      _ = ∑' i : ℕ, ∑' j : ℕ, composeTerm F z i j :=
          Summable.tsum_comm hsum2D
      _ = ∑' q : ℕ × ℕ, composeTerm F z q.1 q.2 :=
          (Summable.tsum_prod hsum2D).symm
      _ = ∑' n : ℕ, ∑ j ∈ Finset.range (n + 1), composeTerm F z (n - j) j :=
          tsum_prod_eq_tsum_fibers (fun q : ℕ × ℕ => composeTerm F z q.1 q.2) hsum2D
      _ = ∑' n : ℕ, (if n = 0 then 1 else 0) * z ^ (Fintype.card F ^ n) :=
          tsum_congr hinner
      _ = z := hfinal

/-! ## 闭球延拓与右逆 -/

/-- **解析左逆（闭球）**：`v z ≤ exp 1` 时 `log_C(e_C z) = z`。

写 `z = θ²w`，则 `v w = v z − 2 ≤ −1`，两次缩放关系把 `θ` 提出。 -/
theorem logCarlitzEval_expCarlitzEvalG_eq_self_ball (hf : 1 ≤ f)
    (hcard : Fintype.card F = p ^ f) {z : LaurentSeries F}
    (hz : Valued.v z ≤ WithZero.exp 1) :
    logCarlitzEval F (expCarlitzEvalG F z) = z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [expCarlitzEvalG_zero, logCarlitzEval_zero]
  · have hvne : Valued.v z ≠ 0 := by
      intro h0
      exact hz0 ((Valuation.zero_iff (Valued.v : Valuation (LaurentSeries F) _)).mp h0)
    obtain ⟨m, hm⟩ : ∃ m : ℤ,
        Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)) :=
      ⟨WithZero.log (Valued.v z), (WithZero.exp_log hvne).symm⟩
    have hm1 : m ≤ 1 := by
      have h' : (WithZero.exp m : WithZero (Multiplicative ℤ)) ≤ WithZero.exp 1 := hm ▸ hz
      exact WithZero.exp_le_exp.mp h'
    set w : LaurentSeries F := ((thetaG F) ^ 2)⁻¹ * z with hwdef
    have hθ2 : (thetaG F) ^ 2 ≠ 0 := pow_ne_zero 2 (thetaG_ne_zero F)
    have hz_eq : (thetaG F) ^ 2 * w = z := by
      rw [hwdef, ← mul_assoc, mul_inv_cancel₀ hθ2, one_mul]
    have hvw : Valued.v w = WithZero.exp (m - 2) := by
      rw [hwdef, Valuation.map_mul, map_inv₀, map_pow, v_thetaG F, hm,
        ← WithZero.exp_nsmul, ← WithZero.exp_neg, nsmul_eq_mul, withZero_exp_mul]
      congr 1
      ring
    have hw_ball : Valued.v w ≤ WithZero.exp (-1) := by
      rw [hvw]
      exact WithZero.exp_le_exp.mpr (by linarith)
    have hw_ball0 : Valued.v w ≤ WithZero.exp 0 := by
      rw [hvw]
      exact WithZero.exp_le_exp.mpr (by linarith)
    have hθw_ball : Valued.v ((thetaG F) * w) ≤ WithZero.exp 0 := by
      rw [Valuation.map_mul, v_thetaG F, hvw, withZero_exp_mul]
      exact WithZero.exp_le_exp.mpr (by linarith)
    have hleft : logCarlitzEval F (expCarlitzEvalG F w) = w :=
      logCarlitzEval_expCarlitzEvalG_eq_self F p f hf hcard hw_ball
    have hstep1 : logCarlitzEval F (expCarlitzEvalG F ((thetaG F) * w))
        = thetaG F * logCarlitzEval F (expCarlitzEvalG F w) :=
      logCarlitzEval_expCarlitzEval_theta_mul_of_nonpos F p f hcard (z := w) hw_ball0
    have hstep2 : logCarlitzEval F (expCarlitzEvalG F ((thetaG F) * ((thetaG F) * w)))
        = thetaG F * logCarlitzEval F (expCarlitzEvalG F ((thetaG F) * w)) :=
      logCarlitzEval_expCarlitzEval_theta_mul_of_nonpos F p f hcard
        (z := (thetaG F) * w) hθw_ball
    have hz_repr : z = (thetaG F) * ((thetaG F) * w) := by
      rw [← hz_eq, pow_two]
      ring
    calc logCarlitzEval F (expCarlitzEvalG F z)
        = logCarlitzEval F (expCarlitzEvalG F ((thetaG F) * ((thetaG F) * w))) := by
          rw [hz_repr]
      _ = thetaG F * logCarlitzEval F (expCarlitzEvalG F ((thetaG F) * w)) := hstep2
      _ = thetaG F * (thetaG F * logCarlitzEval F (expCarlitzEvalG F w)) := by
          rw [hstep1]
      _ = thetaG F * (thetaG F * w) := by rw [hleft]
      _ = z := by rw [hz_repr]

/-- **解析右逆（闭球）**：`v z ≤ exp 1` 时 `e_C(log_C z) = z`。

由左逆于 `log_C z` 得 `log_C(e_C(log_C z)) = log_C z`，再用 `log_C` 在闭球上单射。 -/
theorem expCarlitzEvalG_logCarlitzEval (hf : 1 ≤ f)
    (hcard : Fintype.card F = p ^ f) {z : LaurentSeries F}
    (hz : Valued.v z ≤ WithZero.exp 1) :
    expCarlitzEvalG F (logCarlitzEval F z) = z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [logCarlitzEval_zero, expCarlitzEvalG_zero]
  · have hvne : Valued.v z ≠ 0 := by
      intro h0
      exact hz0 ((Valuation.zero_iff (Valued.v : Valuation (LaurentSeries F) _)).mp h0)
    obtain ⟨m, hm⟩ : ∃ m : ℤ,
        Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)) :=
      ⟨WithZero.log (Valued.v z), (WithZero.exp_log hvne).symm⟩
    have hm1 : m ≤ 1 := by
      have h' : (WithZero.exp m : WithZero (Multiplicative ℤ)) ≤ WithZero.exp 1 := hm ▸ hz
      exact WithZero.exp_le_exp.mp h'
    have hwval : Valued.v (logCarlitzEval F z) = WithZero.exp m := by
      rw [v_logCarlitzEval_eq F hz0 hm hm1, hm]
    have hwball : Valued.v (logCarlitzEval F z) ≤ WithZero.exp 1 := by
      rw [hwval]
      exact WithZero.exp_le_exp.mpr hm1
    have hleft : logCarlitzEval F (expCarlitzEvalG F (logCarlitzEval F z))
        = logCarlitzEval F z :=
      logCarlitzEval_expCarlitzEvalG_eq_self_ball F p f hf hcard hwball
    have hmem : Valued.v (expCarlitzEvalG F (logCarlitzEval F z)) ≤ WithZero.exp 1 :=
      expCarlitzEvalG_mem_ball F hwball
    exact logCarlitzEval_injOn_ball F p f hcard hmem hz hleft

end OmegaGen
end Positive
end FormalDerivativeSchanuel
