import FormalDerivativeSchanuel.Positive.ValuationExtension
import FormalDerivativeSchanuel.Positive.CarlitzEvalGen

/-!
# Carlitz 指数到 `C∞` 的桥接

首先把 `k∞ = LaurentSeries F` 上已证明对所有 `z` 收敛的 Carlitz 指数，
通过连续的 `cInfBaseMap` 映入代数闭包完备化。

其次处理任意 `z : C∞`。完备化中元素的值可由代数闭包元素实现，而代数元的值
有正幂落在基域值群中。固定这样的 `N,r` 后，第 `n` 个指数项的 `N` 次幂赋值
等于基域项 `D_n^{-N}r^{q^n}` 的像，其整数指数为 `(m-Nn)q^n`。
该估计足以证明指数项趋于零，并由非阿基米德可和判据得到可和性。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- 映入 `C∞` 的第 `n` 个基域 Carlitz 指数项。 -/
noncomputable def carlitzCInfExpTerm (z : LaurentSeries F) (n : ℕ) : carlitzCInf F :=
  cInfBaseMap (Valued.v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)))
    ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
      * z ^ (Fintype.card F ^ n))

/-- 基域中的所有 `z` 映射到 `C∞` 后，指数项仍可和。 -/
theorem summable_carlitzCInfExpTerm (z : LaurentSeries F) :
    Summable (carlitzCInfExpTerm F z) := by
  let v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)) := Valued.v
  exact (summable_expCarlitzEvalG F z).map (cInfBaseMap v)
    (continuous_cInfBaseMap_valued (K := LaurentSeries F)
      (Γ := WithZero (Multiplicative ℤ)))

/-- `C∞` 中仅在基域像上定义的 Carlitz 指数级数。 -/
noncomputable def carlitzCInfExpBase (z : LaurentSeries F) : carlitzCInf F :=
  ∑' n, carlitzCInfExpTerm F z n

/-- **基域指数与完备化映射交换**。 -/
theorem cInfBaseMap_expCarlitzEvalG (z : LaurentSeries F) :
    cInfBaseMap (Valued.v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)))
        (expCarlitzEvalG F z)
      = carlitzCInfExpBase F z := by
  let v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)) := Valued.v
  have hsum := summable_expCarlitzEvalG F z
  have hcont := continuous_cInfBaseMap_valued (K := LaurentSeries F)
    (Γ := WithZero (Multiplicative ℤ))
  rw [expCarlitzEvalG, Summable.map_tsum hsum (cInfBaseMap v) hcont]
  rfl

/-- 任意 `C∞` 元素的 Carlitz 指数项。 -/
noncomputable def cInfExpTerm (z : carlitzCInf F) (n : ℕ) : carlitzCInf F :=
  cInfBaseMap (Valued.v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)))
      ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹)
    * z ^ (Fintype.card F ^ n)

section Arbitrary

/-- 固定 `N,r` 后，第 `n` 个指数项的 `N` 次幂赋值等于基域对应项的像赋值。 -/
theorem cInfExpTerm_pow_valuation_eq (z : carlitzCInf F) {N : ℕ} {r : LaurentSeries F}
    (hr : Valued.v z ^ N = Valued.v (cInfBaseMap
      (Valued.v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ))) r))
    (n : ℕ) :
    Valued.v (cInfExpTerm F z n) ^ N =
      Valued.v (cInfBaseMap (Valued.v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)))
        ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹ ^ N
          * r ^ (Fintype.card F ^ n))) := by
  let Q := Fintype.card F ^ n
  have hpow : (Valued.v z ^ Q) ^ N = (Valued.v z ^ N) ^ Q := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  simp only [cInfExpTerm, Valuation.map_mul, Valuation.map_pow]
  rw [mul_pow, hpow, hr]
  simp only [map_mul, map_pow]
  rfl

/-- 基域项 `D_n^{-N}r^{q^n}` 的赋值（包括 `r=0`）。 -/
theorem v_baseExpPowTerm (N n : ℕ) {r : LaurentSeries F} {m : ℤ}
    (hr : Valued.v r = WithZero.exp m) :
    Valued.v ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹ ^ N
        * r ^ (Fintype.card F ^ n))
      = WithZero.exp ((m - N * (n : ℤ)) * ((Fintype.card F ^ n : ℕ) : ℤ)) := by
  rw [map_mul, map_pow, map_pow, map_inv₀, v_carlitzDGen, hr]
  rw [← WithZero.exp_neg, ← WithZero.exp_nsmul, nsmul_eq_mul]
  rw [← WithZero.exp_nsmul, nsmul_eq_mul, withZero_exp_mul]
  congr 1
  push_cast
  ring

/-- 当 `n` 足够大时，`D_n^{-N}r^{q^n}` 的赋值低于任意整数阈值 `exp m₀`。 -/
theorem eventually_v_baseExpPowTerm_lt (N : ℕ) (hN : 0 < N) {r : LaurentSeries F} (m : ℤ)
    (hr : Valued.v r = WithZero.exp m) (m₀ : ℤ) :
    ∀ᶠ n : ℕ in atTop,
      Valued.v ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹ ^ N
        * r ^ (Fintype.card F ^ n)) < WithZero.exp m₀ := by
  have hev1 : ∀ᶠ n : ℕ in atTop, m - N * (n : ℤ) ≤ -1 := by
    refine eventually_atTop.mpr ⟨(m + 1).toNat / N + 1, fun n hn => ?_⟩
    have hNpos : (0 : ℤ) < N := by exact_mod_cast hN
    have hn' : ((m + 1).toNat / N + 1 : ℕ) ≤ n := hn
    have htoNat : m + 1 ≤ ((m + 1).toNat : ℤ) := by
      by_cases h : 0 ≤ m + 1
      · rw [Int.toNat_of_nonneg h]
      · exact le_trans (by omega) (Int.natCast_nonneg _)
    have hcalc : m + 1 ≤ N * (n : ℤ) := by
      have h1 : (((m + 1).toNat / N : ℕ) : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hn'
      have hdiv : ((m + 1).toNat : ℤ) < N * (((m + 1).toNat / N : ℕ) : ℤ) + N := by
        have hmod := Nat.mod_lt (m + 1).toNat hN
        have hdivmod := Nat.div_add_mod (m + 1).toNat N
        exact_mod_cast (show (m + 1).toNat <
          N * ((m + 1).toNat / N) + N by omega)
      nlinarith
    omega
  have hev2 : ∀ᶠ n : ℕ in atTop, -((Fintype.card F ^ n : ℕ) : ℤ) < m₀ := by
    by_cases hm₀0 : 0 ≤ m₀
    · exact Eventually.of_forall fun n => by
        have hpos : (0 : ℤ) < ((Fintype.card F ^ n : ℕ) : ℤ) := by positivity
        linarith
    · have hneg : m₀ < 0 := by omega
      refine eventually_atTop.mpr ⟨(-m₀).toNat + 1, fun n hn => ?_⟩
      have hqge : 2 ^ n ≤ Fintype.card F ^ n :=
        pow_le_pow_left₀ (by norm_num) (two_le_card F) n
      have hlt : n < 2 ^ n := Nat.lt_two_pow_self
      have hn1 : ((-m₀).toNat : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hn
      have htoNat : -m₀ ≤ ((-m₀).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (by linarith)]
      have hbig : (-m₀ : ℤ) < ((Fintype.card F ^ n : ℕ) : ℤ) := by
        have h1 : ((2 ^ n : ℕ) : ℤ) ≤ ((Fintype.card F ^ n : ℕ) : ℤ) := by exact_mod_cast hqge
        have h2 : (n : ℤ) < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast hlt
        linarith
      linarith
  filter_upwards [hev1, hev2] with n hn1 hn2
  rw [v_baseExpPowTerm F N n hr, WithZero.exp_lt_exp]
  have hqpos : (0 : ℤ) < ((Fintype.card F ^ n : ℕ) : ℤ) := by positivity
  have hmul : (m - N * (n : ℤ)) * ((Fintype.card F ^ n : ℕ) : ℤ)
      ≤ -((Fintype.card F ^ n : ℕ) : ℤ) := by
    have := mul_le_mul_of_nonneg_right hn1 hqpos.le
    simpa using this
  linarith

/-- 对任意 `z : C∞`，Carlitz 指数项趋于零。 -/
theorem tendsto_cInfExpTerm_zero (z : carlitzCInf F) :
    Tendsto (cInfExpTerm F z) atTop (nhds 0) := by
  let v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)) := Valued.v
  obtain ⟨N, r, hN, hr⟩ := exists_cInf_pow_eq_baseValuation v z
  rcases eq_or_ne r 0 with rfl | hr0
  · have hz0 : z = 0 := by
      have hpow : Valued.v z ^ N = 0 := by simpa using hr
      exact (Valuation.zero_iff Valued.v).mp (eq_zero_of_pow_eq_zero hpow)
    subst z
    have hzero : cInfExpTerm F 0 = fun _ => 0 := by
      funext n
      simp [cInfExpTerm]
    rw [hzero]
    exact tendsto_const_nhds
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v r = WithZero.exp m :=
    ⟨WithZero.log (Valued.v r), (WithZero.exp_log (by
      intro h
      exact hr0 ((Valuation.zero_iff Valued.v).mp h))).symm⟩
  rw [(Valued.hasBasis_nhds_zero (carlitzCInf F) _).tendsto_right_iff]
  intro γ _
  let Δ := (algebraicClosureValuationSubring v).ValueGroup
  let w : Valuation (carlitzCInf F) Δ := Valued.v
  have hext : v.HasExtension w := cInf_hasExtension_base v
  let γ₀ : MonoidWithZeroHom.ValueGroup₀ (w : carlitzCInf F →*₀ Δ) := γ
  let γΔ : Δ := MonoidWithZeroHom.ValueGroup₀.embedding γ₀
  have hγpos : 0 < γΔ := by
    have h := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
      (f := (w : carlitzCInf F →*₀ Δ)) (a := 0) (b := γ) (Units.zero_lt γ)
    simpa [γΔ] using h
  by_cases hγ1 : γ₀ < 1
  · obtain ⟨x, y, hx, hy, hxy⟩ := w.exists_div_eq_of_unit γ
    obtain ⟨a, ha⟩ := exists_cInf_valuation_eq_algebraicClosure v x
    obtain ⟨b, hb⟩ := exists_cInf_valuation_eq_algebraicClosure v y
    obtain ⟨na, ra, hna, hra⟩ := exists_base_value_pow_eq_of_isAlgebraic v
      (algebraicClosureValuation v) (Algebra.IsAlgebraic.isAlgebraic a)
    obtain ⟨nb, rb, hnb, hrb⟩ := exists_base_value_pow_eq_of_isAlgebraic v
      (algebraicClosureValuation v) (Algebra.IsAlgebraic.isAlgebraic b)
    let N₀ := N * na * nb
    let r₀ : LaurentSeries F := ra ^ (N * nb) / rb ^ (N * na)
    have hapos : 0 < algebraicClosureValuation v a := by rw [← ha]; exact hx
    have hbpos : 0 < algebraicClosureValuation v b := by rw [← hb]; exact hy
    have hra_ne : ra ≠ 0 := by
      intro h
      subst ra
      rw [map_zero] at hra
      exact pow_ne_zero na (ne_of_gt hapos) hra
    have hrb_ne : rb ≠ 0 := by
      intro h
      subst rb
      rw [map_zero] at hrb
      exact pow_ne_zero nb (ne_of_gt hbpos) hrb
    have hr₀ : r₀ ≠ 0 := div_ne_zero (pow_ne_zero _ hra_ne) (pow_ne_zero _ hrb_ne)
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℤ, v r₀ = WithZero.exp m₀ :=
      ⟨WithZero.log (v r₀), (WithZero.exp_log (by
        intro h
        exact hr₀ ((Valuation.zero_iff v).mp h))).symm⟩
    have habΔ : algebraicClosureValuation v a / algebraicClosureValuation v b = γΔ := by
      rw [← ha, ← hb, ← w.embedding_restrict x, ← w.embedding_restrict y, ← map_div₀]
      exact congrArg _ hxy
    have hr₀val : w (cInfBaseMap v r₀) = γΔ ^ N₀ := by
      let _ : Valued (AlgebraicClosure (LaurentSeries F)) Δ :=
        Valued.mk' (algebraicClosureValuation v)
      change w (UniformSpace.Completion.coeRingHom
        (algebraMap (LaurentSeries F) (AlgebraicClosure (LaurentSeries F)) r₀)) = _
      rw [show w (UniformSpace.Completion.coeRingHom _) =
          algebraicClosureValuation v (algebraMap _ _ r₀) from
        Valued.extensionValuation_apply_coe _]
      simp only [r₀, map_div₀, map_pow]
      rw [← hra, ← hrb]
      have hea : (algebraicClosureValuation v a ^ na) ^ (N * nb) =
          algebraicClosureValuation v a ^ N₀ := by
        rw [← pow_mul]
        congr 1
        dsimp [N₀]
        ring
      have heb : (algebraicClosureValuation v b ^ nb) ^ (N * na) =
          algebraicClosureValuation v b ^ N₀ := by
        rw [← pow_mul]
        congr 1
        dsimp [N₀]
        ring
      rw [hea, heb, ← div_pow, habΔ]
    have heventual := eventually_v_baseExpPowTerm_lt F N hN m hm m₀
    filter_upwards [heventual] with n hn
    change w.restrict (cInfExpTerm F z n) < γ
    rw [Valuation.restrict_lt_iff_lt_embedding]
    have hpowval : w (cInfExpTerm F z n) ^ N = w (cInfBaseMap v
        ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹ ^ N
          * r ^ (Fintype.card F ^ n))) := by
      exact cInfExpTerm_pow_valuation_eq F z hr n
    have hmaplt : w (algebraMap (LaurentSeries F) (carlitzCInf F)
        ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹ ^ N
          * r ^ (Fintype.card F ^ n))) <
        w (algebraMap (LaurentSeries F) (carlitzCInf F) r₀) :=
      (Valuation.HasExtension.val_map_lt_iff v w _ r₀).mpr (by rwa [hm₀])
    change w (cInfBaseMap v _) < w (cInfBaseMap v r₀) at hmaplt
    rw [hr₀val] at hmaplt
    have hγΔ1 : γΔ < 1 := by
      have h := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
        (f := (w : carlitzCInf F →*₀ Δ)) hγ1
      simpa [γΔ] using h
    have hNN₀ : N ≤ N₀ := by
      dsimp [N₀]
      have hna : 1 ≤ na := hna
      have hnb : 1 ≤ nb := hnb
      calc
        N = N * 1 := by ring
        _ ≤ N * na := Nat.mul_le_mul_left N hna
        _ = N * na * 1 := by ring
        _ ≤ N * na * nb := Nat.mul_le_mul_left _ hnb
    have hpowle : γΔ ^ N₀ ≤ γΔ ^ N :=
      pow_le_pow_of_le_one hγpos.le hγΔ1.le hNN₀
    have hpowlt : w (cInfExpTerm F z n) ^ N < γΔ ^ N := by
      rw [hpowval]
      exact lt_of_lt_of_le hmaplt hpowle
    exact (pow_lt_pow_iff_left₀
      (zero_le : 0 ≤ w (cInfExpTerm F z n)) hγpos.le hN.ne').mp hpowlt
  · have hγ1 : 1 ≤ γ₀ := le_of_not_gt hγ1
    have hγΔ1 : 1 ≤ γΔ := by
      have h := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
        (f := (w : carlitzCInf F →*₀ Δ)).monotone hγ1
      simpa [γΔ] using h
    have heventual := eventually_v_baseExpPowTerm_lt F N hN m hm 0
    filter_upwards [heventual] with n hn
    change w.restrict (cInfExpTerm F z n) < γ
    rw [Valuation.restrict_lt_iff_lt_embedding]
    have hpowval : w (cInfExpTerm F z n) ^ N = w (cInfBaseMap v
        ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹ ^ N
          * r ^ (Fintype.card F ^ n))) := by
      exact cInfExpTerm_pow_valuation_eq F z hr n
    have hmaplt : w (algebraMap (LaurentSeries F) (carlitzCInf F)
        ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹ ^ N
          * r ^ (Fintype.card F ^ n))) <
        w (algebraMap (LaurentSeries F) (carlitzCInf F) 1) :=
      (Valuation.HasExtension.val_map_lt_iff v w _ 1).mpr (by simpa using hn)
    have hpow1 : w (cInfExpTerm F z n) ^ N < 1 := by
      rw [hpowval]
      change w (cInfBaseMap v _) < w (cInfBaseMap v 1) at hmaplt
      simpa [cInfBaseMap, map_one] using hmaplt
    have hpowlt : w (cInfExpTerm F z n) ^ N < γΔ ^ N :=
      lt_of_lt_of_le hpow1 (one_le_pow₀ hγΔ1)
    exact (pow_lt_pow_iff_left₀
      (zero_le : 0 ≤ w (cInfExpTerm F z n)) hγpos.le hN.ne').mp hpowlt

/-- 任意 `z : C∞` 的 Carlitz 指数项可和。 -/
theorem summable_cInfExpTerm (z : carlitzCInf F) : Summable (cInfExpTerm F z) := by
  have h := tendsto_cInfExpTerm_zero F z
  have hs := NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero (cInfExpTerm F z)
  rw [Nat.cofinite_eq_atTop] at hs
  exact hs.mpr h

/-- 任意 `z : C∞` 的 Carlitz 指数级数。 -/
noncomputable def cInfExp (z : carlitzCInf F) : carlitzCInf F :=
  ∑' n, cInfExpTerm F z n

/-- q 次幂保持 `C∞` 中的可和性。 -/
theorem summable_pow_prime_pow_cInf (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    {g : ℕ → carlitzCInf F} (hg : Summable g) (e : ℕ) :
    Summable (fun n => g n ^ p ^ e) := by
  have hg' : Tendsto g Filter.cofinite (nhds 0) :=
    (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero g).mp hg
  have hcont : Tendsto (fun x : carlitzCInf F => x ^ p ^ e) (nhds 0) (nhds 0) := by
    have hc : Continuous (fun x : carlitzCInf F => x ^ p ^ e) := continuous_pow _
    have := hc.tendsto (0 : carlitzCInf F)
    rwa [zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)] at this
  exact (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mpr (hcont.comp hg')

/-- `C∞` 上 q 次幂与无条件求和交换。 -/
theorem tsum_pow_prime_pow_cInf (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    {g : ℕ → carlitzCInf F} (hg : Summable g) (e : ℕ) :
    (∑' n, g n) ^ p ^ e = ∑' n, g n ^ p ^ e := by
  have hgq := summable_pow_prime_pow_cInf F p f hg e
  have hpartial : ∀ N, (∑ n ∈ Finset.range N, g n) ^ p ^ e =
      ∑ n ∈ Finset.range N, g n ^ p ^ e := by
    intro N
    induction N with
    | zero =>
        rw [Finset.sum_range_zero, Finset.sum_range_zero,
          zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)]
    | succ N ih =>
        rw [Finset.sum_range_succ, add_pow_char_pow, ih, Finset.sum_range_succ]
  have hleft := hg.hasSum.tendsto_sum_nat
  have hright := hgq.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique (hleft.pow (p ^ e)) (hright.congr fun N => (hpartial N).symm)

/-- `C∞` 上的 Carlitz 函数方程：`e_C(θz)=θe_C(z)+e_C(z)^q`。 -/
theorem cInfExp_theta_mul (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (hcard : Fintype.card F = p ^ f) (z : carlitzCInf F) :
    cInfExp F (cInfBaseMap (Valued.v : Valuation (LaurentSeries F) _) (thetaG F) * z)
      = cInfBaseMap (Valued.v : Valuation (LaurentSeries F) _) (thetaG F) * cInfExp F z
        + cInfExp F z ^ Fintype.card F := by
  let v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)) := Valued.v
  let θ : carlitzCInf F := cInfBaseMap v (thetaG F)
  letI : IsTopologicalSemiring (carlitzCInf F) :=
    (carlitzCInf_topologicalRing F).toIsTopologicalSemiring
  have hsumθ := summable_cInfExpTerm F (θ * z)
  have hsumz := summable_cInfExpTerm F z
  have htail : Summable (fun n => cInfExpTerm F (θ * z) (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsumθ
  have htailz : Summable (fun n => cInfExpTerm F z (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsumz
  have hG : Summable (fun n => θ * cInfExpTerm F z (n + 1)) := htailz.mul_left θ
  have hH : Summable (fun n => cInfExpTerm F z n ^ Fintype.card F) := by
    have h := summable_pow_prime_pow_cInf F p f hsumz f
    simpa [hcard] using h
  have hterm : ∀ n, cInfExpTerm F (θ * z) (n + 1) =
      θ * cInfExpTerm F z (n + 1) + cInfExpTerm F z n ^ Fintype.card F := by
    intro n
    have hbase := inv_carlitzDGen_succ_mul_theta_pow F n
    have hm := congrArg (cInfBaseMap v) hbase
    simp only [map_add, map_mul, map_pow, map_inv₀] at hm
    simp only [cInfExpTerm, θ]
    have hpow : (θ * z) ^ Fintype.card F ^ (n + 1) =
        θ ^ Fintype.card F ^ (n + 1) * z ^ Fintype.card F ^ (n + 1) := mul_pow _ _ _
    rw [hpow, ← mul_assoc]
    simp only [map_inv₀]
    rw [hm]
    rw [add_mul, mul_assoc]
    congr 1
    simp only [cInfExpTerm, mul_pow, map_pow]
    ring
  have hsplitθ : cInfExp F (θ * z) = θ * z +
      ∑' n, cInfExpTerm F (θ * z) (n + 1) := by
    rw [cInfExp]
    have hzero : cInfExpTerm F (θ * z) 0 = θ * z := by
      simp [cInfExpTerm, CarlitzGen.carlitzDGen_zero, θ]
    have hsplit := hsumθ.tsum_eq_zero_add
    rw [hzero] at hsplit
    exact hsplit
  have hsplitz : cInfExp F z = z + ∑' n, cInfExpTerm F z (n + 1) := by
    rw [cInfExp]
    have hzero : cInfExpTerm F z 0 = z := by
      simp [cInfExpTerm, CarlitzGen.carlitzDGen_zero]
    have hsplit := hsumz.tsum_eq_zero_add
    rw [hzero] at hsplit
    exact hsplit
  have hsplitq : cInfExp F z ^ Fintype.card F =
      ∑' n, cInfExpTerm F z n ^ Fintype.card F := by
    rw [hcard]
    exact tsum_pow_prime_pow_cInf F p f hsumz f
  rw [hsplitθ]
  calc
    θ * z + ∑' n, cInfExpTerm F (θ * z) (n + 1)
        = θ * z + ∑' n, (θ * cInfExpTerm F z (n + 1) +
            cInfExpTerm F z n ^ Fintype.card F) := by rw [tsum_congr hterm]
    _ = θ * z + (θ * (∑' n, cInfExpTerm F z (n + 1)) +
          ∑' n, cInfExpTerm F z n ^ Fintype.card F) := by
        rw [hG.tsum_add hH]
        exact congrArg (fun x : carlitzCInf F => θ * z +
          (x + ∑' n, cInfExpTerm F z n ^ Fintype.card F)) (htailz.tsum_mul_left θ)
    _ = θ * cInfExp F z + cInfExp F z ^ Fintype.card F := by
        rw [hsplitz]
        have hq : (z + ∑' n, cInfExpTerm F z (n + 1)) ^ Fintype.card F =
            cInfExp F z ^ Fintype.card F := by rw [← hsplitz]
        rw [hq, hsplitq]
        ring

/-- 基域像上的 `cInfExp` 与旧 Carlitz 指数的映射一致。 -/
theorem cInfExp_cInfBaseMap (z : LaurentSeries F) :
    cInfExp F (cInfBaseMap (Valued.v : Valuation (LaurentSeries F) _) z) =
      cInfBaseMap (Valued.v : Valuation (LaurentSeries F) _) (expCarlitzEvalG F z) := by
  rw [cInfExp]
  rw [cInfBaseMap_expCarlitzEvalG F z]
  change (∑' n, cInfExpTerm F (cInfBaseMap _ z) n) = ∑' n, carlitzCInfExpTerm F z n
  apply tsum_congr
  intro n
  simp only [cInfExpTerm, cInfBaseMap, map_mul, map_pow, carlitzCInfExpTerm]

/-- `C∞` 上的 Carlitz 指数是 `F_p`-线性的加性映射。 -/
theorem cInfExp_add (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (hcard : Fintype.card F = p ^ f) (z w : carlitzCInf F) :
    cInfExp F (z + w) = cInfExp F z + cInfExp F w := by
  haveI : CharP (carlitzCInf F) p := carlitzCInf_charP F p
  unfold cInfExp
  have hterm : (fun n => cInfExpTerm F (z + w) n) =
      fun n => cInfExpTerm F z n + cInfExpTerm F w n := by
    funext n
    have hq : Fintype.card F ^ n = p ^ (f * n) := by rw [hcard, ← pow_mul]
    simp only [cInfExpTerm]
    rw [hq, add_pow_char_pow, mul_add]
  rw [hterm]
  exact (summable_cInfExpTerm F z).tsum_add (summable_cInfExpTerm F w)

/-- `C∞` 上的 Carlitz 指数把零送到零。 -/
@[simp]
theorem cInfExp_zero : cInfExp F 0 = 0 := by
  rw [cInfExp]
  have hzero : cInfExpTerm F (0 : carlitzCInf F) = fun _ => 0 := by
    funext n
    simp [cInfExpTerm]
  rw [hzero, tsum_zero]

end Arbitrary

end OmegaGen
end Positive
end FormalDerivativeSchanuel
