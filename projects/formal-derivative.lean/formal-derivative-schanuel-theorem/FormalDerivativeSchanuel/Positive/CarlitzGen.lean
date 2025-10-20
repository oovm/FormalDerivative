import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand

import FormalDerivativeSchanuel.Positive.Carlitz

/-!
# 一般 `q` 的对角引理（25 号 · 「验收按所有 q」的算术核心）

`q ≥ 2` 时，若 `q` 个 `q` 的幂之和等于 `q^m`，则所有指数都等于 `m − 1`。

证明：取最小指数 `emin`，归一化得 `S = Σ_t q^{e_t − emin} = q^{m−emin}`。
模 `q` 下 `S ≡ #{t : e_t = emin} (mod q)`；而 `q^{m−emin}` 被 `q` 整除（`m > emin`），
故该计数是 `q` 的倍数。它介于 `1` 与 `q` 之间，只能是 `q`，于是所有指数相同，
`Σ = q·q^{emin} = q^{emin+1}`，得 `m = emin + 1`。

这推广了 `q = 2` 的 `two_pow_add_two_pow_iff`，是任意素数幂 `q` 下
`exp_C^q` 卷积中「交叉项消失」的算术核心。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace CarlitzGen

/-- **对角引理**：`q` 个 `q` 的幂之和仍是 `q` 的幂时，所有指数相等且为 `m − 1`。 -/
theorem pow_sum_eq_pow_diag {q m : ℕ} (hq : 2 ≤ q) (e : Fin q → ℕ)
    (h : ∑ t, q ^ (e t) = q ^ m) : ∀ t, e t = m - 1 := by
  classical
  have hqpos : 0 < q := by omega
  -- 取最小指数
  obtain ⟨t₀, -, ht₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin q)) e
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set emin := e t₀ with hemin
  have hle : ∀ t, emin ≤ e t := fun t => ht₀ t (Finset.mem_univ t)
  -- 归一化
  have hfac : ∀ t, q ^ (e t) = q ^ emin * q ^ (e t - emin) := fun t => by
    have h1 := hle t
    rw [← pow_add, show emin + (e t - emin) = e t by omega]
  have hsum_fac : (∑ t, q ^ (e t)) = q ^ emin * (∑ t, q ^ (e t - emin)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => hfac t)
  have hS_all : q ^ emin * (∑ t, q ^ (e t - emin)) = q ^ m := by
    rw [← hsum_fac]
    exact h
  have hqpow : 0 < q ^ emin := pow_pos hqpos _
  have hsum_ge : q * q ^ emin ≤ q ^ m := by
    rw [← hS_all]
    have hge : q ≤ ∑ t : Fin q, q ^ (e t - emin) := by
      calc q = ∑ _t : Fin q, 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ ∑ t : Fin q, q ^ (e t - emin) := by
            apply Finset.sum_le_sum
            intro t _
            exact Nat.one_le_pow _ q hqpos
    calc q * q ^ emin = q ^ emin * q := by ring
      _ ≤ q ^ emin * ∑ t : Fin q, q ^ (e t - emin) := Nat.mul_le_mul_left _ hge
  have hm : emin < m := by
    by_contra hcon
    have hme' : m ≤ emin := not_lt.mp hcon
    have hle' : q ^ m ≤ q ^ emin := Nat.pow_le_pow_right hqpos hme'
    have hle2 : q * q ^ emin ≤ q ^ emin := le_trans hsum_ge hle'
    have hq1 : q ^ emin * q ≤ q ^ emin * 1 := by
      rw [mul_one]
      calc q ^ emin * q = q * q ^ emin := by ring
        _ ≤ q ^ emin := hle2
    have := Nat.le_of_mul_le_mul_left hq1 hqpow
    omega
  -- 消去 q^emin
  have hS : ∑ t, q ^ (e t - emin) = q ^ (m - emin) := by
    have h1 : q ^ emin * (∑ t, q ^ (e t - emin)) = q ^ emin * q ^ (m - emin) := by
      rw [hS_all, ← pow_add, show emin + (m - emin) = m by omega]
    exact Nat.eq_of_mul_eq_mul_left hqpow h1
  -- 计数
  set k := (Finset.univ.filter (fun t => e t = emin)).card with hk
  have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨t₀, by simp [hemin]⟩
  have hkq : k ≤ q := by
    have := Finset.card_le_card (Finset.filter_subset (fun t => e t = emin) Finset.univ)
    simpa using this
  have hmod : ((∑ t, q ^ (e t - emin) : ℕ) : ZMod q) = (k : ZMod q) := by
    rw [Nat.cast_sum]
    have hterm : ∀ t : Fin q, ((q ^ (e t - emin) : ℕ) : ZMod q)
        = if e t = emin then 1 else 0 := by
      intro t
      by_cases hte : e t = emin
      · rw [if_pos hte, hte, Nat.sub_self, pow_zero, Nat.cast_one]
      · rw [if_neg hte]
        have hlt := hle t
        have hpos : 0 < e t - emin := by omega
        obtain ⟨d, hd⟩ : ∃ d, e t - emin = d + 1 :=
          ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
        rw [hd]
        simp [ZMod.natCast_self]
    rw [Finset.sum_congr rfl (fun t _ => hterm t)]
    have hcountN : (∑ t : Fin q, if e t = emin then (1 : ℕ) else 0) = k := by
      rw [hk]
      simpa using (Finset.card_filter (s := (Finset.univ : Finset (Fin q)))
        (p := fun t => e t = emin)).symm
    have hcountZ : (∑ t : Fin q, if e t = emin then (1 : ZMod q) else 0) = (k : ZMod q) := by
      rw [← hcountN, Nat.cast_sum]
      exact Finset.sum_congr rfl (fun t _ => by simp)
    exact hcountZ
  have hS0 : ((q ^ (m - emin) : ℕ) : ZMod q) = 0 := by
    have hpos : 0 < m - emin := Nat.sub_pos_of_lt hm
    obtain ⟨d, hd⟩ : ∃ d, m - emin = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hd]
    simp [ZMod.natCast_self]
  have hk0 : (k : ZMod q) = 0 := by
    rw [← hmod, hS, hS0]
  have hdvd : q ∣ k := by
    have hZ : (q : ℤ) ∣ (k : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (k : ℤ) q).mp (by push_cast; exact hk0)
    exact_mod_cast hZ
  have hk_eq : k = q := by
    have h1 : q ≤ k := Nat.le_of_dvd (by omega) hdvd
    omega
  -- 所有指数相等
  have hfilter : Finset.univ.filter (fun t => e t = emin) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← hk, hk_eq]
    exact (Fintype.card_fin q).symm
  have hall : ∀ t, e t = emin := by
    intro t
    have hmem : t ∈ Finset.univ.filter (fun t => e t = emin) := by
      rw [hfilter]
      exact Finset.mem_univ t
    exact (Finset.mem_filter.mp hmem).2
  -- 于是和 = q^{emin+1}
  have hsum_eq : ∑ t : Fin q, q ^ (e t) = q ^ (emin + 1) := by
    rw [Finset.sum_congr rfl (fun t _ => by rw [hall t])]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ, mul_comm]
  have hme : m = emin + 1 := by
    rw [hsum_eq] at h
    exact (Nat.pow_right_injective hq h).symm
  intro t
  rw [hall t, hme]
  omega

/-! ## 一般 `q` 的 Carlitz 分母与指数 -/

variable {K : Type*} [Field K]

/-- 一般 `q` 的 Carlitz 分母：`D_0 = 1`，`D_{n+1} = (θ^{q^{n+1}} − θ)·D_n^q`。
`q = 2` 时就是 `Carlitz.carlitzD`。 -/
noncomputable def carlitzDGen (q : ℕ) (θ : K) : ℕ → K
  | 0 => 1
  | n + 1 => (θ ^ q ^ (n + 1) - θ) * carlitzDGen q θ n ^ q

@[simp]
theorem carlitzDGen_zero (q : ℕ) (θ : K) : carlitzDGen q θ 0 = 1 := rfl

theorem carlitzDGen_succ (q : ℕ) (θ : K) (n : ℕ) :
    carlitzDGen q θ (n + 1) = (θ ^ q ^ (n + 1) - θ) * carlitzDGen q θ n ^ q := rfl

/-- 分母非零：若 `∀ m ≥ 1, θ^{q^m} ≠ θ`，则所有 `D_n ≠ 0`。 -/
theorem carlitzDGen_ne_zero (q : ℕ) (θ : K)
    (hD : ∀ m, 1 ≤ m → θ ^ q ^ m ≠ θ) (n : ℕ) : carlitzDGen q θ n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [carlitzDGen_succ]
      exact mul_ne_zero (sub_ne_zero.mpr (hD (n + 1) (by omega))) (pow_ne_zero _ ih)

/-- 一般 `q` 的 Carlitz 指数：`exp_C = Σ_i z^{q^i} / D_i`。 -/
noncomputable def expCarlitzGen (q : ℕ) (hq : 1 < q) (θ : K) : PowerSeries K :=
  by
  classical
  exact PowerSeries.mk fun n =>
    if h : ∃ i, n = q ^ i then (carlitzDGen q θ (Nat.log q n))⁻¹ else 0

/-- `exp_C` 在 `q^i` 次项的系数为 `D_i⁻¹`。 -/
theorem coeff_expCarlitzGen_pow (q : ℕ) (hq : 1 < q) (θ : K) (i : ℕ) :
    PowerSeries.coeff (q ^ i) (expCarlitzGen q hq θ) = (carlitzDGen q θ i)⁻¹ := by
  classical
  rw [expCarlitzGen, PowerSeries.coeff_mk, dif_pos ⟨i, rfl⟩, Nat.log_pow hq i]

/-- 非 `q` 的幂次项系数为零。 -/
theorem coeff_expCarlitzGen_not_pow (q : ℕ) (hq : 1 < q) (θ : K) (n : ℕ)
    (hn : ∀ i, n ≠ q ^ i) :
    PowerSeries.coeff n (expCarlitzGen q hq θ) = 0 := by
  classical
  rw [expCarlitzGen, PowerSeries.coeff_mk, dif_neg (fun ⟨i, hi⟩ => hn i hi)]

/-- 一次项系数为 `1`（归一化 `z`）。 -/
theorem coeff_expCarlitzGen_one (q : ℕ) (hq : 1 < q) (θ : K) :
    PowerSeries.coeff 1 (expCarlitzGen q hq θ) = 1 := by
  show PowerSeries.coeff (q ^ 0) (expCarlitzGen q hq θ) = 1
  rw [coeff_expCarlitzGen_pow, carlitzDGen_zero, inv_one]

variable {K : Type*} [Field K] {q : ℕ} [ExpChar K q]

/-- **`exp_C^q` 的系数**：`q ∤ n` 时为零；`n = q·m` 时为 `frobenius(c_m)`。

这取代了 `q = 2` 时逐对 swap 的卷积论证：对任意素 `q`，`exp_C^q` 的系数只在
`q` 的倍数位置非零，且该位置系数是原系数的 `q` 次幂。 -/
theorem coeff_expCarlitzGen_pow' (hq : q.Prime) (θ : K) (n : ℕ) :
    PowerSeries.coeff n (expCarlitzGen q hq.one_lt θ ^ q)
      = if h : q ∣ n then frobenius K q (PowerSeries.coeff (n / q)
          (expCarlitzGen q hq.one_lt θ)) else 0 := by
  classical
  have hmain : expCarlitzGen q hq.one_lt θ ^ q
      = PowerSeries.map (frobenius K q) (PowerSeries.expand q hq.ne_zero
          (expCarlitzGen q hq.one_lt θ)) :=
    (PowerSeries.map_frobenius_expand (p := q) (hp := hq.ne_zero)).symm
  rw [hmain]
  by_cases h : q ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [dif_pos (dvd_mul_right q m), PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
    have hdiv : (q * m) / q = m := by
      rw [Nat.mul_comm q m, Nat.mul_div_cancel _ hq.pos]
    rw [hdiv]
  · simp only [dif_neg h, PowerSeries.coeff_map,
      PowerSeries.coeff_expand_of_not_dvd (p := q) (hp := hq.ne_zero) (m := n) (φ :=
        expCarlitzGen q hq.one_lt θ) h]
    simp

/-- **`exp_C^q` 的系数（乘式指标）**：`q·m` 处为 `frobenius(c_m)`。 -/
theorem coeff_expCarlitzGen_pow_mul (hq : q.Prime) (θ : K) (m : ℕ) :
    PowerSeries.coeff (q * m) (expCarlitzGen q hq.one_lt θ ^ q)
      = frobenius K q (PowerSeries.coeff m (expCarlitzGen q hq.one_lt θ)) := by
  classical
  have hmain : expCarlitzGen q hq.one_lt θ ^ q
      = PowerSeries.map (frobenius K q) (PowerSeries.expand q hq.ne_zero
          (expCarlitzGen q hq.one_lt θ)) :=
    (PowerSeries.map_frobenius_expand (p := q) (hp := hq.ne_zero)).symm
  rw [hmain, PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]

/-! ## 一般素 `q` 的函数方程 -/

/-- `exp_C(θz)` 的系数刻画：`θ^n · c_n`。 -/
noncomputable def expCarlitzGenTheta (q : ℕ) (hq : 1 < q) (θ : K) : PowerSeries K :=
  PowerSeries.mk fun n => θ ^ n * PowerSeries.coeff n (expCarlitzGen q hq θ)

/-- **一般素 `q` 的 Carlitz 模相容性**：
`exp_C(θz) = θ·exp_C(z) + exp_C(z)^q`。

这是 25 号归一化 `C_θ(X) = θX + X^q` 下的交换性 `exp_C ∘ C_θ = C_θ ∘ exp_C`，
对任意素 `q` 成立（`q = 2` 的情形见 `Carlitz.expCarlitz_theta`）。 -/
theorem expCarlitzGen_theta (hq : q.Prime) (θ : K)
    (hD : ∀ m, 1 ≤ m → θ ^ q ^ m ≠ θ) :
    expCarlitzGenTheta q hq.one_lt θ
      = PowerSeries.C θ * expCarlitzGen q hq.one_lt θ
        + expCarlitzGen q hq.one_lt θ ^ q := by
  classical
  ext n
  rw [expCarlitzGenTheta, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul,
    coeff_expCarlitzGen_pow' hq θ n]
  by_cases h : ∃ i, n = q ^ i
  · obtain ⟨i, rfl⟩ := h
    rcases i with _|i
    · -- n = 1 = q^0
      rw [pow_zero]
      rw [coeff_expCarlitzGen_one]
      have hnd : ¬ q ∣ 1 := by
        intro hd
        have h1 := Nat.le_of_dvd (by norm_num) hd
        have h2 := hq.two_le
        omega
      rw [dif_neg hnd]
      ring
    · -- n = q^{i+1}
      rw [coeff_expCarlitzGen_pow q hq.one_lt θ (i + 1)]
      have hpow : q ^ (i + 1) = q * q ^ i := by rw [pow_succ]; ring
      have hdiv : q * q ^ i / q = q ^ i := by
        rw [Nat.mul_comm q (q ^ i)]
        exact Nat.mul_div_cancel _ hq.pos
      rw [hpow, dif_pos (dvd_mul_right q (q ^ i)), hdiv,
        coeff_expCarlitzGen_pow q hq.one_lt θ i, carlitzDGen_succ, frobenius_def]
      have hne : carlitzDGen q θ i ≠ 0 := carlitzDGen_ne_zero q θ hD i
      have hsub : θ ^ q ^ (i + 1) - θ ≠ 0 := sub_ne_zero.mpr (hD (i + 1) (by omega))
      have hdi : (θ ^ q ^ (i + 1) - θ) * carlitzDGen q θ i ^ q ≠ 0 :=
        mul_ne_zero hsub (pow_ne_zero _ hne)
      rw [inv_pow]
      field_simp
      ring
  · -- n 不是 q 的幂
    have hn : ∀ i, n ≠ q ^ i := fun i hi => h ⟨i, hi⟩
    rw [coeff_expCarlitzGen_not_pow q hq.one_lt θ n hn]
    by_cases hqdn : q ∣ n
    · obtain ⟨m, rfl⟩ := hqdn
      have hm : ¬ ∃ i, m = q ^ i := by
        rintro ⟨i, hi⟩
        exact h ⟨i + 1, by rw [hi, pow_succ]; ring⟩
      have hdivm : q * m / q = m := by
        rw [Nat.mul_comm q m]
        exact Nat.mul_div_cancel _ hq.pos
      rw [dif_pos (dvd_mul_right q m), hdivm,
        coeff_expCarlitzGen_not_pow q hq.one_lt θ m (fun i hi => hm ⟨i, hi⟩)]
      simp
    · rw [dif_neg hqdn]
      simp

/-! ## 素数幂 `q = p^f`（25 号「验收按所有 q」）

`ExpChar K q` 按定义只允许素 `q`（或 `q = 1`），所以素数幂情形必须改写成
`p`-Frobenius 的 `f` 次迭代：`exp_C^{p^f} = map (iterateFrobenius K p f) (expand (p^f) exp_C)`，
由 `PowerSeries.map_iterateFrobenius_expand` 给出。系数与函数方程的论证与素 `q` 逐字平行。 -/

section PrimePower

variable {K : Type*} [Field K] {p : ℕ} [ExpChar K p]

/-- 素数幂 `p^f`（`f ≥ 1`）大于 `1`。 -/
theorem one_lt_prime_pow (hp : p.Prime) {f : ℕ} (hf : 1 ≤ f) : 1 < p ^ f :=
  one_lt_pow' hp.one_lt (by omega)

/-- **`exp_C^{p^f}` 的系数**：`p^f ∤ n` 时为零；`n = p^f·m` 时为
`iterateFrobenius K p f (c_m) = c_m^{p^f}`。 -/
theorem coeff_expCarlitzGen_pow_prime_pow (hp : p.Prime) {f : ℕ} (hf : 1 ≤ f)
    (θ : K) (n : ℕ) :
    PowerSeries.coeff n (expCarlitzGen (p ^ f) (one_lt_prime_pow hp hf) θ ^ p ^ f)
      = if h : p ^ f ∣ n then
          iterateFrobenius K p f
            (PowerSeries.coeff (n / p ^ f)
              (expCarlitzGen (p ^ f) (one_lt_prime_pow hp hf) θ))
        else 0 := by
  classical
  have hmain : expCarlitzGen (p ^ f) (one_lt_prime_pow hp hf) θ ^ p ^ f
      = PowerSeries.map (iterateFrobenius K p f)
          (PowerSeries.expand (p ^ f) (pow_ne_zero f hp.ne_zero)
            (expCarlitzGen (p ^ f) (one_lt_prime_pow hp hf) θ)) :=
    (PowerSeries.map_iterateFrobenius_expand (p := p) (hp := hp.ne_zero)
      (f := expCarlitzGen (p ^ f) (one_lt_prime_pow hp hf) θ) (n := f)).symm
  rw [hmain]
  by_cases h : p ^ f ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [dif_pos (dvd_mul_right (p ^ f) m), PowerSeries.coeff_map,
      PowerSeries.coeff_expand_mul]
    have hdiv : (p ^ f * m) / p ^ f = m := by
      rw [Nat.mul_comm (p ^ f) m]
      exact Nat.mul_div_cancel _ (pow_pos hp.pos f)
    rw [hdiv]
  · simp only [dif_neg h, PowerSeries.coeff_map,
      PowerSeries.coeff_expand_of_not_dvd (p := p ^ f) (hp := pow_ne_zero f hp.ne_zero)
        (m := n) (φ := expCarlitzGen (p ^ f) (one_lt_prime_pow hp hf) θ) h]
    simp

/-- **素数幂 `q = p^f` 的 Carlitz 模相容性**：
`exp_C(θz) = θ·exp_C(z) + exp_C(z)^{p^f}`。 -/
theorem expCarlitzGen_theta_prime_pow (hp : p.Prime) {f : ℕ} (hf : 1 ≤ f) (θ : K)
    (hD : ∀ m, 1 ≤ m → θ ^ ((p ^ f) ^ m) ≠ θ) :
    expCarlitzGenTheta (p ^ f) (one_lt_prime_pow hp hf) θ
      = PowerSeries.C θ * expCarlitzGen (p ^ f) (one_lt_prime_pow hp hf) θ
        + expCarlitzGen (p ^ f) (one_lt_prime_pow hp hf) θ ^ p ^ f := by
  classical
  ext n
  rw [expCarlitzGenTheta, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul,
    coeff_expCarlitzGen_pow_prime_pow hp hf θ n]
  by_cases h : ∃ i, n = (p ^ f) ^ i
  · obtain ⟨i, rfl⟩ := h
    rcases i with _ | i
    · rw [pow_zero, coeff_expCarlitzGen_one]
      have hnd : ¬ p ^ f ∣ 1 := by
        intro hd
        have h1 := Nat.le_of_dvd (by norm_num) hd
        have h2 : 2 ≤ p ^ f := by
          have := one_lt_prime_pow hp hf
          omega
        omega
      rw [dif_neg hnd]
      ring
    · rw [coeff_expCarlitzGen_pow (p ^ f) (one_lt_prime_pow hp hf) θ (i + 1)]
      have hpow : (p ^ f) ^ (i + 1) = p ^ f * (p ^ f) ^ i := by rw [pow_succ]; ring
      have hdiv : p ^ f * (p ^ f) ^ i / (p ^ f) = (p ^ f) ^ i := by
        rw [Nat.mul_comm (p ^ f) ((p ^ f) ^ i)]
        exact Nat.mul_div_cancel _ (pow_pos hp.pos f)
      rw [hpow, dif_pos (dvd_mul_right (p ^ f) ((p ^ f) ^ i)), hdiv,
        coeff_expCarlitzGen_pow (p ^ f) (one_lt_prime_pow hp hf) θ i, carlitzDGen_succ,
        iterateFrobenius_def]
      have hne : carlitzDGen (p ^ f) θ i ≠ 0 := carlitzDGen_ne_zero (p ^ f) θ hD i
      have hsub : θ ^ ((p ^ f) ^ (i + 1)) - θ ≠ 0 :=
        sub_ne_zero.mpr (hD (i + 1) (by omega))
      have hdi : (θ ^ ((p ^ f) ^ (i + 1)) - θ) * carlitzDGen (p ^ f) θ i ^ (p ^ f) ≠ 0 :=
        mul_ne_zero hsub (pow_ne_zero _ hne)
      rw [inv_pow]
      field_simp
      ring
  · have hn : ∀ i, n ≠ (p ^ f) ^ i := fun i hi => h ⟨i, hi⟩
    rw [coeff_expCarlitzGen_not_pow (p ^ f) (one_lt_prime_pow hp hf) θ n hn]
    by_cases hqdn : p ^ f ∣ n
    · obtain ⟨m, rfl⟩ := hqdn
      have hm : ¬ ∃ i, m = (p ^ f) ^ i := by
        rintro ⟨i, hi⟩
        exact h ⟨i + 1, by rw [hi, pow_succ]; ring⟩
      have hdivm : p ^ f * m / (p ^ f) = m := by
        rw [Nat.mul_comm (p ^ f) m]
        exact Nat.mul_div_cancel _ (pow_pos hp.pos f)
      rw [dif_pos (dvd_mul_right (p ^ f) m), hdivm,
        coeff_expCarlitzGen_not_pow (p ^ f) (one_lt_prime_pow hp hf) θ m
          (fun i hi => hm ⟨i, hi⟩)]
      simp
    · rw [dif_neg hqdn]
      simp

end PrimePower

/-! ## 与 `q = 2` 专用层的对接

`Positive.Carlitz` 与 `Positive.CarlitzFuncEq` 是 `q = 2` 的独立实现。
下面的桥接引理保证两层完全一致，避免并行开发产生漂移。 -/

/-- `q = 2` 时一般分母退化为 `Carlitz.carlitzD`。 -/
theorem carlitzDGen_two_eq {K : Type*} [Field K] [CharP K 2] (θ : K) (n : ℕ) :
    carlitzDGen 2 θ n = Carlitz.carlitzD θ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [carlitzDGen_succ, ih, Carlitz.carlitzD_succ]

/-- `q = 2` 时一般指数等于 `Carlitz.expCarlitz`。 -/
theorem expCarlitzGen_two_eq {K : Type*} [Field K] [CharP K 2] (θ : K) :
    expCarlitzGen 2 (by norm_num) θ = Carlitz.expCarlitz θ := by
  classical
  ext n
  rw [expCarlitzGen, Carlitz.expCarlitz, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases h : ∃ i, n = 2 ^ i
  · rw [dif_pos h, dif_pos h, carlitzDGen_two_eq]
  · rw [dif_neg h, dif_neg h]

end CarlitzGen
end Positive
end FormalDerivativeSchanuel
