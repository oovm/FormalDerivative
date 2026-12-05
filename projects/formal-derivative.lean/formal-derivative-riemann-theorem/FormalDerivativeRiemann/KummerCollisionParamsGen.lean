import FormalDerivativeRiemann.KummerBombieriMainGenR

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 矩形族碰撞的显式充分条件（逻辑块 S86）

取 `K₀=g`、`f≡1 (mod m)`，并令 `t` 同时超过维数下界与 `2f+2g`，则

`V−g+1+f(g−1) < (mK−f)(t−g+1)`

自动成立。证明只使用 `g≥1`、`m≥2` 与 `2g=(m−1)(d−1)`；
关键余量为 `mK−f=mg+m−1`，其量级为 `mg`，足以吸收左侧的 `fg`。

由此 S85 的主定理可去掉碰撞假设，只保留 `f,e≡1 mod m`、
整塔整除性与单位根存在。整塔一致的 `p^r` 选择仍未处理。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 碰撞不等式的纯算术核心。 -/
theorem kummerCollision_aux {m f g u : ℕ} (hm : 2 ≤ m) (hf : 1 ≤ f)
    (hg : 1 ≤ g) (hu : 2 * f + g + 1 ≤ u) :
    g * (m + 1) + (m - 1) + f * g < (m * g + m - 1) * u := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have hsub : m + 2 - 1 = m + 1 := by omega
  simp only [hsub]
  set b : ℕ := g + 1 with hb_def
  set A : ℕ := (m + 2) * b with hA_def
  set v : ℕ := m + 1 with hv_def
  have hbpos : 0 < b := by omega
  have hAv : b < A + v := by
    rw [hA_def, hv_def]
    nlinarith
  have hfb : f * b < f * (A + v) :=
    (Nat.mul_lt_mul_left (by omega)).mpr hAv
  have hfb2 : f * (A + v) ≤ 2 * f * (A + v) := by
    rw [show 2 * f * (A + v) = f * (A + v) + f * (A + v) by ring]
    omega
  have h1 : A + b + v < (A + v) + b * (A + v) := by
    have hprod : A + v ≤ b * (A + v) := by
      simpa using Nat.mul_le_mul_right (A + v) (show 1 ≤ b by omega)
    omega
  have hL : b * (m + 2 + 1) + (m + 1) + f * b
      = A + b + v + f * b := by
    rw [hA_def, hv_def]
    ring
  have hΔ : (m + 2) * b + (m + 2) - 1 = A + v := by
    rw [hA_def, hv_def]
    omega
  rw [hL, hΔ]
  have hstep := add_lt_add h1 hfb
  calc
    A + b + v + f * b
        < (A + v) + b * (A + v) + f * (A + v) := by
          simpa [Nat.add_assoc] using hstep
    _ ≤ (A + v) + b * (A + v) + 2 * f * (A + v) :=
          Nat.add_le_add_left hfb2 _
    _ = (A + v) * (2 * f + b + 1) := by ring
    _ ≤ (A + v) * u := Nat.mul_le_mul_left _ hu

/-- **`K₀=g` 时矩形族碰撞不等式自动成立**。 -/
theorem kummerCollision_rect_of_modEq_one
    {m d g f t : ℕ} (hm : 2 ≤ m) (hf1 : 1 ≤ f)
    (hrem : f % m = 1) (hg1 : 1 ≤ g)
    (hg : 2 * g = (m - 1) * (d - 1))
    (ht : 2 * f + 2 * g ≤ t) :
    kummerRectV m d (f / m + g + 1) - g + 1 + f * (g - 1)
      < (m * (f / m + g + 1) - f) * (t - g + 1) := by
  have hdiv : m * (f / m) + f % m = f := Nat.div_add_mod f m
  have hmf : m * (f / m) = f - 1 := by omega
  have hKsub : f / m + g + 1 - 1 = f / m + g :=
    Nat.add_sub_cancel (f / m + g) 1
  have hgB : g ≤ (m - 1) * d := g_le_mul_pred_of_two_mul_eq hg
  have hBV : (m - 1) * d ≤ kummerRectV m d (f / m + g + 1) := by
    unfold kummerRectV
    exact Nat.le_add_right _ _
  have hgV : g ≤ kummerRectV m d (f / m + g + 1) := hgB.trans hBV
  have htG : g ≤ t := by omega
  have hVeq : kummerRectV m d (f / m + g + 1)
      = (m - 1) * d + (f - 1) + m * g := by
    unfold kummerRectV
    rw [hKsub, Nat.mul_add, hmf]
    omega
  have hΔ : m * (f / m + g + 1) - f = m * g + m - 1 := by
    have hmul : m * (f / m + g + 1) = f + (m - 1) + m * g := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    rw [hmul]
    omega
  have h2g : 2 * g + (m - 1) = (m - 1) * d := by
    rw [hg]
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · rw [hd0] at hg
      norm_num at hg
      omega
    · have hd : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
      calc
        (m - 1) * (d - 1) + (m - 1)
            = (m - 1) * ((d - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = (m - 1) * d := by rw [hd]
  have hVsplit : kummerRectV m d (f / m + g + 1)
      = g + (g + (m - 1) + (f - 1) + m * g) := by
    rw [hVeq, ← h2g]
    ring
  have hVsub : kummerRectV m d (f / m + g + 1) - g + 1
      = g + m + (f - 1) + m * g := by
    rw [hVsplit, Nat.add_sub_cancel_left]
    omega
  have hfgadd : f * (g - 1) + f = f * g := by
    calc
      f * (g - 1) + f = f * (g - 1) + f * 1 := by rw [Nat.mul_one]
      _ = f * ((g - 1) + 1) := (Nat.mul_add f (g - 1) 1).symm
      _ = f * g := by rw [Nat.sub_add_cancel hg1]
  have hmain : (kummerRectV m d (f / m + g + 1) - g + 1 + f * (g - 1)) + f
      = (g * (m + 1) + (m - 1) + f * g) + f := by
    calc
      (kummerRectV m d (f / m + g + 1) - g + 1 + f * (g - 1)) + f
          = (kummerRectV m d (f / m + g + 1) - g + 1)
              + (f * (g - 1) + f) := by omega
      _ = (g + m + (f - 1) + m * g) + f * g := by rw [hVsub, hfgadd]
      _ = (g * (m + 1) + (m - 1) + f * g) + f := by
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
        have hf1' : f - 1 + 1 = f := Nat.sub_add_cancel hf1
        ring_nf at hm1 hf1' ⊢
        omega
  have hlhs : kummerRectV m d (f / m + g + 1) - g + 1 + f * (g - 1)
      = g * (m + 1) + (m - 1) + f * g :=
    Nat.add_right_cancel hmain
  rw [hlhs, hΔ]
  apply kummerCollision_aux hm hf1 hg1
  omega

/-- **无显式碰撞前提的一般 Kummer 曲线平方根界**。 -/
theorem kummerPointCount_le_sqrt_gen_r_of_large
    {m d g Ag q q' s r : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.natDegree = d) (hd1 : 1 ≤ d)
    (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1))
    (hsr : r ≤ s) (hr : 1 ≤ r)
    (htdim : (m - 1) * d ≤ p ^ s)
    (hlarge : 2 * p ^ (s - r) + 2 * g ≤ p ^ s)
    (hf : p ^ (s - r) = m * q' + 1)
    (he : p ^ (s + r) = m * q + 1)
    (hcard : Fintype.card F = p ^ (2 * s))
    {R : Finset F} (hRcard : R.card = m) (hRroot : ∀ ζ ∈ R, ζ ^ m = 1) :
    ((kummerAffineCurvePoints m D).card : ℝ)
      ≤ (Fintype.card F : ℝ)
        + (((((m - 1) * d + m * g) * p ^ r + 1 : ℕ) : ℝ))
            * Real.sqrt (Fintype.card F) + d := by
  have hpp : p.Prime := Fact.out
  have hfpos : 1 ≤ p ^ (s - r) := Nat.one_le_pow _ _ hpp.pos
  have hrem : p ^ (s - r) % m = 1 := by
    rw [hf, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    omega
  have hcoll := kummerCollision_rect_of_modEq_one
    (m := m) (d := d) (g := g) (f := p ^ (s - r)) (t := p ^ s)
    hm hfpos hrem hg1 hg hlarge
  exact kummerPointCount_le_sqrt_gen_r (F := F) p hD hd1 hco (by omega)
    hg hg1 hAg hsr hr htdim hf he hcard hcoll hRcard hRroot

/-- Euler 周期：`totient m ∣ a` 时 `m∣p^a−1`。 -/
theorem dvd_pow_sub_one_of_totient_dvd {p m a : ℕ}
    (hcop : Nat.Coprime p m) (ha : Nat.totient m ∣ a) :
    m ∣ p ^ a - 1 := by
  obtain ⟨k, rfl⟩ := ha
  rw [pow_mul]
  have h := (Nat.ModEq.pow_totient (x := p) (n := m) hcop).pow k
  simp only [one_pow] at h
  exact h.symm.dvd'

/-- 有限域的乘法循环群给出恰好 `m` 个 `m` 次单位根（`m∣#F−1`）。 -/
theorem exists_card_roots_eq_m_of_dvd_card_sub_one
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 0 < m) (hdvd : m ∣ Fintype.card F - 1) :
    ∃ R : Finset F, R.card = m ∧ ∀ ζ ∈ R, ζ ^ m = 1 := by
  classical
  have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have hdvd' : m ∣ Fintype.card Fˣ := by rw [hcard]; exact hdvd
  have htot : Finset.card (Finset.univ.filter (fun a : Fˣ => orderOf a = m))
      = Nat.totient m := by
    simpa only [Finset.card_filter] using IsCyclic.card_orderOf_eq_totient hdvd'
  have hpos : 0 < Nat.totient m := Nat.totient_pos.mpr hm
  have hcardpos : 0 < (Finset.univ.filter (fun a : Fˣ => orderOf a = m)).card := by
    rw [htot]
    exact hpos
  obtain ⟨ζu, hζu⟩ := Finset.card_pos.mp hcardpos
  have horder : orderOf ζu = m := (Finset.mem_filter.mp hζu).2
  let R : Finset F := (Finset.range m).image (fun k => ((ζu ^ k : Fˣ) : F))
  have hinj : Set.InjOn (fun k => ((ζu ^ k : Fˣ) : F)) (Finset.range m : Finset ℕ) := by
    intro a ha b hb hab
    have ha' : a < m := Finset.mem_range.mp ha
    have hb' : b < m := Finset.mem_range.mp hb
    have hu : ζu ^ a = ζu ^ b := Units.val_injective hab
    have hmod : a ≡ b [MOD orderOf ζu] := pow_eq_pow_iff_modEq.mp hu
    rw [horder] at hmod
    exact Nat.ModEq.eq_of_lt_of_lt hmod ha' hb'
  refine ⟨R, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro ζ hζ
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hζ
    have hu : (ζu ^ k) ^ m = 1 := by
      rw [pow_right_comm, ← horder, pow_orderOf_eq_one, one_pow]
    have hv := congrArg (fun u : Fˣ => (u : F)) hu
    simpa using hv

/-- `m∣N−1` 且 `N≥1` 时 `N=mq+1`。 -/
theorem exists_eq_mul_add_one_of_dvd_sub_one {m N : ℕ}
    (hN : 1 ≤ N) (h : m ∣ N - 1) : ∃ q, N = m * q + 1 := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, by omega⟩

/-- **Euler 周期一致误差的一般平方根点界**。

只要 `L=totient m` 同时整除 `s−r` 与 `s+r`，就自动有
`m∣p^{s±r}−1` 与 `m∣p^{2s}−1`，后者给出全部 `m` 次单位根。
`r` 可随 `s` 取有界余数（`r≤2L`），故误差系数 `p^r` 可与塔层无关。

当 `2≤r` 且 `g≤p^{s-r}` 时，`B=(m−1)d≤4g`，从而
`B≤p^s` 与 `2p^{s-r}+2g≤p^s` 都自动成立。 -/
theorem kummerPointCount_le_sqrt_tower_gen
    {m d g Ag s r : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.natDegree = d) (hd1 : 1 ≤ d)
    (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1))
    (hcop : Nat.Coprime p m)
    (hr2 : 2 ≤ r) (hsr : r ≤ s)
    (hminus : Nat.totient m ∣ s - r)
    (hplus : Nat.totient m ∣ s + r)
    (hgpow : g ≤ p ^ (s - r))
    (hcard : Fintype.card F = p ^ (2 * s)) :
    ((kummerAffineCurvePoints m D).card : ℝ)
      ≤ (Fintype.card F : ℝ)
        + (((((m - 1) * d + m * g) * p ^ r + 1 : ℕ) : ℝ))
            * Real.sqrt (Fintype.card F) + d := by
  have hm0 : 0 < m := by omega
  have hr1 : 1 ≤ r := by omega
  have hdvdm : m ∣ p ^ (s - r) - 1 :=
    dvd_pow_sub_one_of_totient_dvd hcop hminus
  have hdvdp : m ∣ p ^ (s + r) - 1 :=
    dvd_pow_sub_one_of_totient_dvd hcop hplus
  have hpowpos : ∀ a : ℕ, 1 ≤ p ^ a := fun a => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  obtain ⟨q', hf⟩ := exists_eq_mul_add_one_of_dvd_sub_one (hpowpos _) hdvdm
  obtain ⟨q, he⟩ := exists_eq_mul_add_one_of_dvd_sub_one (hpowpos _) hdvdp
  have h2s : Nat.totient m ∣ 2 * s := by
    have hsum := Nat.dvd_add hminus hplus
    have heq : s - r + (s + r) = 2 * s := by omega
    rwa [heq] at hsum
  have hdvdCardPow : m ∣ p ^ (2 * s) - 1 :=
    dvd_pow_sub_one_of_totient_dvd hcop h2s
  have hdvdCard : m ∣ Fintype.card F - 1 := by
    rw [hcard]
    exact hdvdCardPow
  obtain ⟨R, hRcard, hRroot⟩ := exists_card_roots_eq_m_of_dvd_card_sub_one hm0 hdvdCard
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpowr : 4 ≤ p ^ r := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
      _ ≤ p ^ r := Nat.pow_le_pow_right (by omega) hr2
  have hd2 : 2 ≤ d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · rw [hd0] at hg
      norm_num at hg
      omega
    · rcases eq_or_lt_of_le hd1 with hd1eq | hd1lt
      · rw [hd1eq] at hg
        norm_num at hg
        omega
      · omega
  have hdsub : 1 ≤ d - 1 := by omega
  have hm_le : m - 1 ≤ (m - 1) * (d - 1) := by
    calc
      m - 1 = (m - 1) * 1 := by rw [Nat.mul_one]
      _ ≤ (m - 1) * (d - 1) := Nat.mul_le_mul_left _ hdsub
  have hBle : (m - 1) * d ≤ 4 * g := by
    have hdsplit : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    rw [hdsplit, Nat.mul_add, Nat.mul_one]
    omega
  have hpowAdd : p ^ r * p ^ (s - r) = p ^ s := by
    rw [← pow_add]
    congr 1
    omega
  have htdim : (m - 1) * d ≤ p ^ s := by
    rw [← hpowAdd]
    calc
      (m - 1) * d ≤ 4 * g := hBle
      _ ≤ 4 * p ^ (s - r) := Nat.mul_le_mul_left 4 hgpow
      _ ≤ p ^ r * p ^ (s - r) := Nat.mul_le_mul_right _ hpowr
  have hlarge : 2 * p ^ (s - r) + 2 * g ≤ p ^ s := by
    rw [← hpowAdd]
    have h2 : 2 * p ^ (s - r) + 2 * g ≤ 4 * p ^ (s - r) := by
      omega
    exact h2.trans (Nat.mul_le_mul_right _ hpowr)
  exact kummerPointCount_le_sqrt_gen_r_of_large (F := F) p hD hd1 hco hm hg hg1 hAg
    hsr hr1 htdim hlarge hf he hcard hRcard hRroot

/-- **`s=Lk` 时的固定误差版本**：统一取 `r=2L`，故 `p^r=p^{2L}` 与 `k` 无关。 -/
theorem kummerPointCount_le_sqrt_tower_multiple
    {m d g Ag s k : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.natDegree = d) (hd1 : 1 ≤ d)
    (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1))
    (hcop : Nat.Coprime p m) (hL : 0 < Nat.totient m)
    (hs : s = Nat.totient m * k) (hk : 2 ≤ k)
    (hgpow : g ≤ p ^ (s - 2 * Nat.totient m))
    (hcard : Fintype.card F = p ^ (2 * s)) :
    ((kummerAffineCurvePoints m D).card : ℝ)
      ≤ (Fintype.card F : ℝ)
        + (((((m - 1) * d + m * g) * p ^ (2 * Nat.totient m) + 1 : ℕ) : ℝ))
            * Real.sqrt (Fintype.card F) + d := by
  have hLpos := hL
  have hr2 : 2 ≤ 2 * Nat.totient m := by omega
  have hsr : 2 * Nat.totient m ≤ s := by
    rw [hs]
    nlinarith
  have hminus : Nat.totient m ∣ s - 2 * Nat.totient m := by
    refine ⟨k - 2, ?_⟩
    rw [hs]
    have h2L : 2 * Nat.totient m = Nat.totient m * 2 := by ring
    rw [h2L, ← Nat.mul_sub_left_distrib]
  have hplus : Nat.totient m ∣ s + 2 * Nat.totient m := by
    refine ⟨k + 2, ?_⟩
    rw [hs]
    ring
  exact kummerPointCount_le_sqrt_tower_gen p hD hd1 hco hm hg hg1 hAg hcop
    hr2 hsr hminus hplus hgpow hcard

/-- 塔层阈值：`k≥g+2` 时 `g≤p^{L(k−2)}`。 -/
theorem g_le_pow_totient_mul_sub_two (p m g : ℕ) (hp : 2 ≤ p)
    (hL : 0 < Nat.totient m) {k : ℕ} (hk : g + 2 ≤ k) :
    g ≤ p ^ (Nat.totient m * k - 2 * Nat.totient m) := by
  have hg : g < p ^ g := Nat.lt_pow_self (by omega : 1 < p)
  have hexp : g ≤ Nat.totient m * k - 2 * Nat.totient m := by
    have h1 : Nat.totient m * k - 2 * Nat.totient m = Nat.totient m * (k - 2) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [h1]
    calc
      g ≤ k - 2 := by omega
      _ = 1 * (k - 2) := by rw [Nat.one_mul]
      _ ≤ Nat.totient m * (k - 2) := Nat.mul_le_mul_right _ hL
  exact hg.le.trans (Nat.pow_le_pow_right (by omega) hexp)

/-- 给定 `p,m,g`，塔层从 `k₀=g` 起均有 `g≤p^{Lk}`。 -/
theorem exists_tower_threshold (p m g : ℕ) (hp : 2 ≤ p) (hL : 0 < Nat.totient m) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, g ≤ p ^ (Nat.totient m * k) := by
  refine ⟨g, fun k hk => ?_⟩
  have hg : g < p ^ g := Nat.lt_pow_self (by omega : 1 < p)
  have hLg : g ≤ Nat.totient m * k := by
    calc
      g ≤ k := hk
      _ = 1 * k := by rw [Nat.one_mul]
      _ ≤ Nat.totient m * k := Nat.mul_le_mul_right k hL
  exact hg.le.trans (Nat.pow_le_pow_right (by omega) hLg)

end Kummer
end FormalDerivativeRiemann
