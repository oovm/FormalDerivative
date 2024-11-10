import FormalDerivativeParity.Estimates.FixedSumFibering
import Mathlib.Tactic

/-!
# 固定模数 `3 · 5 · 7` 筛：半素数余项候选的逐偶数上界

固定偶数 `N`，`I` 取素数区间 `[R, 2R)`（`R ≥ 11`）。对每个 `r ∈ I`，
候选的余因子 `q` 位于整数区间 `r < q ≤ (N - 2) / r`，长度

    X_r = max 0 (⌊(N - 2) / r⌋ - r)。

本模块证明**固定模数**带来的计数上界，即纸面上的

    B_I(N) ≤ Σ_{r ∈ I} min { X_r,
        ⌊X_r / 105⌋ · V_N + min (V_N, X_r mod 105) + 3 },

其中 `V_N = ∏_{ℓ ∈ {3,5,7}} (ℓ - 2 + 1_{ℓ ∣ N})`，权重取单位权。

## 证明结构

1. `sieveGood N r q`：`q` 与 `N - r q` 同时不被 `3, 5, 7` 整除。
2. 模每个 `ℓ`，允许剩余类至多 `ℓ - 2 + 1_{ℓ ∣ N}` 个：`q ≡ 0` 总被禁；
   若 `ℓ ∤ N`，线性方程 `r q ≡ N (mod ℓ)` 还有一个非零解（`ℓ ∤ r` 保证可逆）。
3. 任意连续 105 个整数中，`sieveGood` 的个数不超过
   `|A_3| |A_5| |A_7| ≤ V_N`；映射 `q ↦ (q % 3, q % 5, q % 7)` 在长度 105 的
   区间上单射，因为 `105 = 3 · 5 · 7` 两两互素。
4. 把候选区间切成完整 105 块与尾部，得到逐区间的块计数上界。
5. 被筛掉的真解只能是 `N - r q ∈ {3, 5, 7}`，每个 `r` 至多补 3 项。
6. 对 `r ∈ I` 求和：单位权下 `groupedWeight` 就是按 `r` 分组的有效项计数
   （与 `FixedSumFibering` 的分组恒等式同一分组），逐项代入上面的界。

**范围说明**：本界是固定模数的常数比例节省（`gcd(N,105)=1` 时每 105 项
只剩 15 个允许类），**不是**随 `N` 增长的对数节省；单个因子区间的上界
也不能直接推出哥德巴赫正性。
-/

namespace FormalDerivativeParity

open scoped BigOperators

/-- 参与固定模数筛的三个素数。 -/
def sievePrimes : Finset ℕ := {3, 5, 7}

/-- 多重筛条件：`q` 与 `N - r * q` 都不落在 `3, 5, 7` 的零剩余类。 -/
abbrev sieveGood (N r q : ℕ) : Prop :=
  ∀ ℓ ∈ sievePrimes, q % ℓ ≠ 0 ∧ (N - r * q) % ℓ ≠ 0

/-- 每个完整 105 项区间的允许类个数
`V_N = ∏_{ℓ ∈ {3,5,7}} (ℓ - 2 + 1_{ℓ ∣ N})`。 -/
def sieveVolume (N : ℕ) : ℕ :=
  (3 - 2 + if 3 ∣ N then 1 else 0) * (5 - 2 + if 5 ∣ N then 1 else 0) *
    (7 - 2 + if 7 ∣ N then 1 else 0)

/-- 模 `ℓ` 的允许剩余类：非零且 `N - r * y` 不被 `ℓ` 整除。 -/
def allowedResidues (N r ℓ : ℕ) : Finset ℕ :=
  (Finset.range ℓ).filter (fun y => y ≠ 0 ∧ (N - r * y) % ℓ ≠ 0)

/-- 固定 `r` 的候选 `q` 区间 `(r, (N - 2) / r]`，即 `r q ≤ N - 2`。 -/
def sieveRange (N r : ℕ) : Finset ℕ :=
  Finset.Ioc r ((N - 2) / r)

/-- 有效项：`q` 素且 `N - r q` 素。 -/
def validPairs (N r : ℕ) : Finset ℕ :=
  (sieveRange N r).filter (fun q => q.Prime ∧ (N - r * q).Prime)

/-- 候选区间长度 `X_r = max 0 (⌊(N - 2) / r⌋ - r)`。 -/
def candidateLength (N r : ℕ) : ℕ :=
  (N - 2) / r - r

/-- 素数区间 `[R, 2R)`。 -/
def primeInterval (R : ℕ) : Finset ℕ :=
  (Finset.Ico R (2 * R)).filter Nat.Prime

/-- `sieveGood` 自动排除 `r q ≥ N`；因此用到 `N - r q` 时可视为真减法。 -/
theorem sieveGood_lt {N r q : ℕ} (h : sieveGood N r q) : r * q < N := by
  have h3 := h 3 (by simp [sievePrimes])
  have hne : N - r * q ≠ 0 := by
    intro h0
    exact h3.2 (by simp [h0])
  omega

/-- 若 `ℓ` 是素因子且 `ℓ ∤ r`、`ℓ ∤ N`，则线性同余
`r y ≡ N (mod ℓ)` 有一个非零的小解 `0 < y < ℓ`。 -/
theorem exists_bad_residue {ℓ N r : ℕ} (hℓ : ℓ.Prime) (hr : ¬ ℓ ∣ r) (hN : ¬ ℓ ∣ N) :
    ∃ y, y < ℓ ∧ y ≠ 0 ∧ (N - r * y) % ℓ = 0 := by
  have hcop : Nat.Coprime r ℓ := (hℓ.coprime_iff_not_dvd.mpr hr).symm
  set c := ((r⁻¹ : ZMod ℓ).val * N) % ℓ with hc
  have hlt : c < ℓ := Nat.mod_lt _ hℓ.pos
  have hrc : ((r * c : ℕ) : ZMod ℓ) = (N : ZMod ℓ) := by
    have hc_cast : (c : ZMod ℓ) = ((r⁻¹ : ZMod ℓ).val : ZMod ℓ) * (N : ZMod ℓ) := by
      rw [hc, ZMod.natCast_mod, Nat.cast_mul]
    rw [Nat.cast_mul, hc_cast, ← mul_assoc, ZMod.mul_val_inv hcop, one_mul]
  have hcne : c ≠ 0 := by
    intro hc0
    have hN0 : (N : ZMod ℓ) = 0 := by
      rw [← hrc, hc0]
      simp
    exact hN ((ZMod.natCast_eq_zero_iff N ℓ).mp hN0)
  refine ⟨c, hlt, hcne, ?_⟩
  rcases Nat.lt_or_ge N (r * c) with hlt' | hle
  · rw [Nat.sub_eq_zero_of_le hlt'.le, Nat.zero_mod]
  · have hcast : ((N - r * c : ℕ) : ZMod ℓ) = 0 := by
      rw [Nat.cast_sub hle, hrc, sub_self]
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff (N - r * c) ℓ).mp hcast)

/-- 模 `ℓ` 的允许类个数上界：`ℓ - 2 + 1_{ℓ ∣ N}`。 -/
theorem allowedResidues_card_le {ℓ N r : ℕ} (hℓ : ℓ.Prime) (hr : ¬ ℓ ∣ r) :
    (allowedResidues N r ℓ).card ≤ ℓ - 2 + (if ℓ ∣ N then 1 else 0) := by
  classical
  by_cases hN : ℓ ∣ N
  · have hsub : allowedResidues N r ℓ ⊆ (Finset.range ℓ).erase 0 := by
      intro y hy
      rw [allowedResidues, Finset.mem_filter] at hy
      obtain ⟨hyr, hyne, -⟩ := hy
      exact Finset.mem_erase.mpr ⟨hyne, hyr⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hℓ.pos), Finset.card_range] at hcard
    rw [ite_eq_left hN]
    omega
  · obtain ⟨y0, hy0lt, hy0ne, hy0bad⟩ := exists_bad_residue hℓ hr hN
    have hsub : allowedResidues N r ℓ ⊆ ((Finset.range ℓ).erase 0).erase y0 := by
      intro y hy
      rw [allowedResidues, Finset.mem_filter] at hy
      obtain ⟨hyr, hyne, hybad⟩ := hy
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hyne, hyr⟩⟩
      intro hyy0
      exact hybad (hyy0 ▸ hy0bad)
    have hcard := Finset.card_le_card hsub
    have hmem0 : (0 : ℕ) ∈ Finset.range ℓ := Finset.mem_range.mpr hℓ.pos
    have hmemY : y0 ∈ (Finset.range ℓ).erase 0 :=
      Finset.mem_erase.mpr ⟨hy0ne, Finset.mem_range.mpr hy0lt⟩
    rw [Finset.card_erase_of_mem hmemY, Finset.card_erase_of_mem hmem0,
      Finset.card_range] at hcard
    rw [ite_eq_right hN]
    omega

/-- `sieveGood` 的 `q` 模每个 `ℓ` 都落在允许类中。 -/
theorem sieveGood_mem_allowed {N r q : ℕ} (hg : sieveGood N r q) :
    ∀ ℓ ∈ sievePrimes, q % ℓ ∈ allowedResidues N r ℓ := by
  intro ℓ hℓ
  obtain ⟨hqne, hlin⟩ := hg ℓ hℓ
  have hℓpos : 0 < ℓ := by
    have hsp : ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7 := by simpa [sievePrimes] using hℓ
    rcases hsp with rfl | rfl | rfl <;> norm_num
  have hltN : r * q < N := sieveGood_lt hg
  have hmodlt : q % ℓ < ℓ := Nat.mod_lt q hℓpos
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmodlt, hqne, ?_⟩
  have hmul : r * (q % ℓ) + r * (ℓ * (q / ℓ)) = r * q := by
    rw [← Nat.mul_add, Nat.mod_add_div]
  have hle : r * (q % ℓ) ≤ r * q := by
    rw [← hmul]
    exact Nat.le_add_right _ _
  have hdecomp : N - r * (q % ℓ) = (N - r * q) + r * (ℓ * (q / ℓ)) := by
    omega
  rw [hdecomp]
  have hrewrite : r * (ℓ * (q / ℓ)) = (r * (q / ℓ)) * ℓ := by ring
  rw [hrewrite, Nat.add_mul_mod_self_right]
  exact hlin

/-- 任意连续 105 个整数中，`sieveGood` 的个数不超过 `V_N`。
映射 `q ↦ (q % 3, q % 5, q % 7)` 在长度 105 的区间上单射。 -/
theorem block_good_card_le (N r a : ℕ)
    (hr : ∀ ℓ ∈ sievePrimes, ¬ ℓ ∣ r) :
    ((Finset.Ico a (a + 105)).filter (fun q => sieveGood N r q)).card ≤
      sieveVolume N := by
  classical
  set B := (Finset.Ico a (a + 105)).filter (fun q => sieveGood N r q) with hB
  set T := (allowedResidues N r 3 ×ˢ allowedResidues N r 5) ×ˢ
    allowedResidues N r 7 with hT
  have hmaps : ∀ q ∈ B, ((q % 3, q % 5), q % 7) ∈ T := by
    intro q hq
    rw [hB, Finset.mem_filter] at hq
    obtain ⟨-, hg⟩ := hq
    have h3 := sieveGood_mem_allowed hg 3 (by simp [sievePrimes])
    have h5 := sieveGood_mem_allowed hg 5 (by simp [sievePrimes])
    have h7 := sieveGood_mem_allowed hg 7 (by simp [sievePrimes])
    rw [hT]
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h3, h5⟩, h7⟩
  have hinj : Set.InjOn (fun q => ((q % 3, q % 5), q % 7)) (B : Set ℕ) := by
    intro q1 hq1 q2 hq2 heq
    rw [Finset.mem_coe] at hq1 hq2
    rw [hB, Finset.mem_filter, Finset.mem_Ico] at hq1 hq2
    obtain ⟨⟨hq1a, hq1b⟩, -⟩ := hq1
    obtain ⟨⟨hq2a, hq2b⟩, -⟩ := hq2
    have h3 : q1 % 3 = q2 % 3 := congrArg (fun t : (ℕ × ℕ) × ℕ => t.1.1) heq
    have h5 : q1 % 5 = q2 % 5 := congrArg (fun t : (ℕ × ℕ) × ℕ => t.1.2) heq
    have h7 : q1 % 7 = q2 % 7 := congrArg (fun t : (ℕ × ℕ) × ℕ => t.2) heq
    have h35 : q1 ≡ q2 [MOD 3 * 5] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 5)).mp
        ⟨by simpa [Nat.ModEq] using h3, by simpa [Nat.ModEq] using h5⟩
    have h105 : q1 ≡ q2 [MOD (3 * 5) * 7] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (3 * 5) 7)).mp
        ⟨h35, by simpa [Nat.ModEq] using h7⟩
    have h105' : q1 ≡ q2 [MOD 105] := by simpa using h105
    rcases le_total q1 q2 with hle | hle
    · have hdvd : 105 ∣ q2 - q1 := (Nat.modEq_iff_dvd' hle).mp h105'
      have hzero : q2 - q1 = 0 := by
        rcases Nat.eq_zero_or_pos (q2 - q1) with h | h
        · exact h
        · have := Nat.le_of_dvd h hdvd
          omega
      omega
    · have hdvd : 105 ∣ q1 - q2 := (Nat.modEq_iff_dvd' hle).mp h105'.symm
      have hzero : q1 - q2 = 0 := by
        rcases Nat.eq_zero_or_pos (q1 - q2) with h | h
        · exact h
        · have := Nat.le_of_dvd h hdvd
          omega
      omega
  have hcard := Finset.card_le_card_of_injOn (fun q => ((q % 3, q % 5), q % 7)) hmaps hinj
  have hTcard : T.card = (allowedResidues N r 3).card * (allowedResidues N r 5).card *
      (allowedResidues N r 7).card := by
    rw [hT, Finset.card_product, Finset.card_product]
  have h3 := allowedResidues_card_le (N := N) (r := r) (ℓ := 3) (by norm_num)
    (hr 3 (by simp [sievePrimes]))
  have h5 := allowedResidues_card_le (N := N) (r := r) (ℓ := 5) (by norm_num)
    (hr 5 (by simp [sievePrimes]))
  have h7 := allowedResidues_card_le (N := N) (r := r) (ℓ := 7) (by norm_num)
    (hr 7 (by simp [sievePrimes]))
  calc B.card ≤ T.card := hcard
    _ = (allowedResidues N r 3).card * (allowedResidues N r 5).card *
          (allowedResidues N r 7).card := hTcard
    _ ≤ (3 - 2 + if 3 ∣ N then 1 else 0) * (5 - 2 + if 5 ∣ N then 1 else 0) *
          (7 - 2 + if 7 ∣ N then 1 else 0) := by gcongr
    _ = sieveVolume N := rfl

/-- 把任意长度 `X` 的整数区间切成完整 105 块与尾部：`sieveGood` 的总数
不超过 `⌊X/105⌋ V_N + min (V_N, X mod 105)`。 -/
theorem interval_good_card_le (N r a X : ℕ)
    (hr : ∀ ℓ ∈ sievePrimes, ¬ ℓ ∣ r) :
    ((Finset.Ico a (a + X)).filter (fun q => sieveGood N r q)).card ≤
      X / 105 * sieveVolume N + min (sieveVolume N) (X % 105) := by
  classical
  induction X using Nat.strong_induction_on generalizing a with
  | _ X ih =>
    rcases lt_or_ge X 105 with hlt | hge
    · have hsub : Finset.Ico a (a + X) ⊆ Finset.Ico a (a + 105) := by
        intro q hq
        rw [Finset.mem_Ico] at hq ⊢
        omega
      have hblock := block_good_card_le N r a hr
      have hmono : ((Finset.Ico a (a + X)).filter (fun q => sieveGood N r q)).card ≤
          ((Finset.Ico a (a + 105)).filter (fun q => sieveGood N r q)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      have hXle : ((Finset.Ico a (a + X)).filter (fun q => sieveGood N r q)).card ≤ X := by
        calc _ ≤ (Finset.Ico a (a + X)).card := Finset.card_filter_le _ _
          _ = X := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]
      have hdiv : X / 105 = 0 := Nat.div_eq_of_lt hlt
      have hmod : X % 105 = X := Nat.mod_eq_of_lt hlt
      rw [hdiv, hmod, zero_mul, Nat.zero_add]
      exact le_min (hmono.trans hblock) hXle
    · have h105 : 105 ≤ X := hge
      set Y := X - 105 with hYdef
      have hX : X = Y + 105 := by omega
      have hsplit : Finset.Ico a (a + X) =
          Finset.Ico a (a + 105) ∪ Finset.Ico (a + 105) (a + X) := by
        ext q
        rw [Finset.mem_Ico, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.Ico a (a + 105)) (Finset.Ico (a + 105) (a + X)) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        rw [Finset.mem_Ico] at hq1 hq2
        omega
      have hunion : ((Finset.Ico a (a + X)).filter (fun q => sieveGood N r q)) =
          ((Finset.Ico a (a + 105)).filter (fun q => sieveGood N r q)) ∪
          ((Finset.Ico (a + 105) (a + X)).filter (fun q => sieveGood N r q)) := by
        rw [hsplit, Finset.filter_union]
      have hdisj' : Disjoint ((Finset.Ico a (a + 105)).filter (fun q => sieveGood N r q))
          ((Finset.Ico (a + 105) (a + X)).filter (fun q => sieveGood N r q)) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        rw [Finset.mem_filter] at hq1 hq2
        exact (Finset.disjoint_left.mp hdisj) hq1.1 hq2.1
      have hblock := block_good_card_le N r a hr
      have hEqX : a + X = (a + 105) + Y := by omega
      have hstep : ((Finset.Ico (a + 105) (a + X)).filter (fun q => sieveGood N r q)).card ≤
          Y / 105 * sieveVolume N + min (sieveVolume N) (Y % 105) := by
        have hrec := ih Y (by omega) (a + 105)
        simpa [hEqX] using hrec
      have hdiv : (Y + 105) / 105 = Y / 105 + 1 := by simp
      have hmod : (Y + 105) % 105 = Y % 105 := by simp
      rw [hunion, Finset.card_union_of_disjoint hdisj']
      calc ((Finset.Ico a (a + 105)).filter (fun q => sieveGood N r q)).card +
            ((Finset.Ico (a + 105) (a + X)).filter (fun q => sieveGood N r q)).card
          ≤ sieveVolume N +
              (Y / 105 * sieveVolume N + min (sieveVolume N) (Y % 105)) :=
            add_le_add hblock hstep
        _ = (Y / 105 + 1) * sieveVolume N + min (sieveVolume N) (Y % 105) := by ring
        _ = (Y + 105) / 105 * sieveVolume N + min (sieveVolume N) ((Y + 105) % 105) := by
            rw [hdiv, hmod]
        _ = X / 105 * sieveVolume N + min (sieveVolume N) (X % 105) := by rw [← hX]

/-- 候选区间恰是长度 `X_r` 的整数区间。 -/
theorem sieveRange_eq_Ico (N r : ℕ) :
    sieveRange N r = Finset.Ico (r + 1) (r + 1 + candidateLength N r) := by
  set M := (N - 2) / r with hM
  have hc : candidateLength N r = M - r := by rw [candidateLength, hM]
  rw [hc]
  unfold sieveRange
  rw [hM]
  ext q
  rw [Finset.mem_Ioc, Finset.mem_Ico]
  omega

/-- 若 `r ≥ 11` 为素数，则 `3, 5, 7` 都不整除 `r`，逆元存在。 -/
theorem sievePrime_not_dvd_of_prime {r : ℕ} (hr : r.Prime) (hr11 : 11 ≤ r) :
    ∀ ℓ ∈ sievePrimes, ¬ ℓ ∣ r := by
  intro ℓ hℓ hdvd
  have hspec : ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7 := by simpa [sievePrimes] using hℓ
  have hℓprime : ℓ.Prime := by rcases hspec with rfl | rfl | rfl <;> norm_num
  have hℓle : ℓ ≤ 7 := by rcases hspec with rfl | rfl | rfl <;> norm_num
  have heq : ℓ = r := (Nat.prime_dvd_prime_iff_eq hℓprime hr).mp hdvd
  omega

/-- 被 `3·5·7` 筛排除的有效项至多三个：真解只能有
`N - r q ∈ {3, 5, 7}`，而 `q ↦ N - r q` 在有效项上单射。 -/
theorem badValidPairs_card_le (N r : ℕ) (hr : r.Prime) (hr11 : 11 ≤ r) :
    ((validPairs N r).filter (fun q => ¬ sieveGood N r q)).card ≤ 3 := by
  classical
  have hmaps : ∀ q ∈ (validPairs N r).filter (fun q => ¬ sieveGood N r q),
      N - r * q ∈ ({3, 5, 7} : Finset ℕ) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqv, hqbad⟩ := hq
    rw [validPairs, Finset.mem_filter, sieveRange, Finset.mem_Ioc] at hqv
    obtain ⟨⟨hrq, -⟩, hqprime, hpqprime⟩ := hqv
    have hrq2 : 2 ≤ N - r * q := hpqprime.two_le
    by_contra hnotmem
    apply hqbad
    intro ℓ hℓ
    have hspec : ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7 := by simpa [sievePrimes] using hℓ
    have hℓprime : ℓ.Prime := by rcases hspec with rfl | rfl | rfl <;> norm_num
    have hℓle : ℓ ≤ 7 := by rcases hspec with rfl | rfl | rfl <;> norm_num
    have hℓltq : ℓ < q := by omega
    constructor
    · intro hdvd
      have hdvd' : ℓ ∣ q := Nat.dvd_of_mod_eq_zero hdvd
      have := (Nat.prime_dvd_prime_iff_eq hℓprime hqprime).mp hdvd'
      omega
    · intro hdvd
      have hdvd' : ℓ ∣ N - r * q := Nat.dvd_of_mod_eq_zero hdvd
      have hEq : ℓ = N - r * q := (Nat.prime_dvd_prime_iff_eq hℓprime hpqprime).mp hdvd'
      exact hnotmem (hEq ▸ hℓ)
  have hinj : Set.InjOn (fun q => N - r * q)
      ((validPairs N r).filter (fun q => ¬ sieveGood N r q) : Set ℕ) := by
    intro q1 hq1 q2 hq2 heq
    rw [Finset.mem_coe] at hq1 hq2
    rw [Finset.mem_filter] at hq1 hq2
    obtain ⟨hq1v, -⟩ := hq1
    obtain ⟨hq2v, -⟩ := hq2
    rw [validPairs, Finset.mem_filter] at hq1v hq2v
    obtain ⟨-, -, hpq1⟩ := hq1v
    obtain ⟨-, -, hpq2⟩ := hq2v
    have h1 : 2 ≤ N - r * q1 := hpq1.two_le
    have h2 : 2 ≤ N - r * q2 := hpq2.two_le
    have hle1 : r * q1 ≤ N := by omega
    have hle2 : r * q2 ≤ N := by omega
    have heq'' : N - r * q1 = N - r * q2 := heq
    have heq' : r * q1 = r * q2 := by
      calc r * q1 = N - (N - r * q1) := (Nat.sub_sub_self hle1).symm
        _ = N - (N - r * q2) := by rw [heq'']
        _ = r * q2 := Nat.sub_sub_self hle2
    exact Nat.eq_of_mul_eq_mul_left hr.pos heq'
  have hcard := Finset.card_le_card_of_injOn (fun q => N - r * q) hmaps hinj
  simpa using hcard

/-- 固定 `r` 的有效项上界：候选长度与筛后块计数加三个例外取较小者。 -/
theorem validPairs_card_le (N r : ℕ) (hr : r.Prime) (hr11 : 11 ≤ r) :
    (validPairs N r).card ≤
      min (candidateLength N r)
        (candidateLength N r / 105 * sieveVolume N +
          min (sieveVolume N) (candidateLength N r % 105) + 3) := by
  classical
  have hnotdvd : ∀ ℓ ∈ sievePrimes, ¬ ℓ ∣ r := sievePrime_not_dvd_of_prime hr hr11
  have hleX : (validPairs N r).card ≤ candidateLength N r := by
    calc (validPairs N r).card ≤ (sieveRange N r).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = candidateLength N r := by
          rw [sieveRange, candidateLength, Nat.card_Ioc]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := validPairs N r) (p := fun q => sieveGood N r q)
  have hgoodcard : ((validPairs N r).filter (fun q => sieveGood N r q)).card ≤
      candidateLength N r / 105 * sieveVolume N +
        min (sieveVolume N) (candidateLength N r % 105) := by
    have hsub : (validPairs N r).filter (fun q => sieveGood N r q) ⊆
        (sieveRange N r).filter (fun q => sieveGood N r q) := by
      intro q hq
      obtain ⟨hqv, hg⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqr, -⟩ := Finset.mem_filter.mp hqv
      exact Finset.mem_filter.mpr ⟨hqr, hg⟩
    have hmono := Finset.card_le_card hsub
    have hbound := interval_good_card_le N r (r + 1) (candidateLength N r) hnotdvd
    rw [sieveRange_eq_Ico] at hmono
    exact hmono.trans hbound
  have hbadcard := badValidPairs_card_le N r hr hr11
  have hbound2 : (validPairs N r).card ≤
      candidateLength N r / 105 * sieveVolume N +
        min (sieveVolume N) (candidateLength N r % 105) + 3 := by
    rw [← hsplit]
    exact add_le_add hgoodcard hbadcard
  exact le_min hleX hbound2

/-- `gcd(N, 105) = 1` 时每个完整 105 项区间只剩 `1 · 3 · 5 = 15` 个允许类。 -/
theorem sieveVolume_eq_fifteen {N : ℕ} (h : Nat.Coprime N 105) : sieveVolume N = 15 := by
  have h3 : ¬ 3 ∣ N := by
    intro hd
    have hg : 3 ∣ Nat.gcd N 105 := Nat.dvd_gcd hd (by norm_num)
    rw [h] at hg
    norm_num at hg
  have h5 : ¬ 5 ∣ N := by
    intro hd
    have hg : 5 ∣ Nat.gcd N 105 := Nat.dvd_gcd hd (by norm_num)
    rw [h] at hg
    norm_num at hg
  have h7 : ¬ 7 ∣ N := by
    intro hd
    have hg : 7 ∣ Nat.gcd N 105 := Nat.dvd_gcd hd (by norm_num)
    rw [h] at hg
    norm_num at hg
  simp [sieveVolume, h3, h5, h7]

/-- 单位权下，分组权重等于各 `r` 的有效项个数之和
（`r` 取素数时，窗口条件与 `r q ≤ N - 2` 互相等价）。 -/
theorem groupedWeight_one_eq_sum_validPairs (N : ℕ) (I : Finset ℕ)
    (hI : ∀ r ∈ I, r.Prime) :
    groupedWeight N I (fun _ => 1) = ∑ r ∈ I, ((validPairs N r).card : ℝ) := by
  classical
  unfold groupedWeight
  rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  refine Finset.sum_congr rfl ?_
  intro r hr
  simp only []
  rw [Finset.sum_boole]
  have hfilter : (primeWindow N).filter
      (fun q => r.Prime ∧ r < q ∧ Nat.Prime (N - r * q)) = validPairs N r := by
    ext q
    simp only [primeWindow, validPairs, sieveRange, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨-, hqprime⟩, -, hrq, hpq⟩
      have hq2 : 2 ≤ N - r * q := hpq.two_le
      have hrqle : r * q ≤ N - 2 := by omega
      refine ⟨⟨hrq, ?_⟩, hqprime, hpq⟩
      rw [Nat.le_div_iff_mul_le (hI r hr).pos]
      simpa [mul_comm] using hrqle
    · rintro ⟨⟨hrq, hqle⟩, hqprime, hpq⟩
      have hrqle : q * r ≤ N - 2 := (Nat.le_div_iff_mul_le (hI r hr).pos).mp hqle
      have hrqle' : r * q ≤ N - 2 := by rw [mul_comm]; exact hrqle
      have hqN : q ≤ N := by
        have hqle' : q ≤ r * q := Nat.le_mul_of_pos_left q (hI r hr).pos
        omega
      exact ⟨⟨Nat.lt_succ_of_le hqN, hqprime⟩, hI r hr, hrq, hpq⟩
  rw [hfilter]

/-- **固定模数 `3 · 5 · 7` 筛的逐偶数上界**。

`I` 取 `[R, 2R)` 中的素数，`R ≥ 11` 且 `(2R)^2 ≤ N`；单位权下

    B_I(N) ≤ Σ_{r ∈ I} min { X_r,
        ⌊X_r / 105⌋ · V_N + min (V_N, X_r mod 105) + 3 }。

这是固定模数的常数比例节省，不是随 `N` 增长的对数节省。 -/
theorem fixedSieve_bound (N R : ℕ) (hR : 11 ≤ R) (_hN : (2 * R) ^ 2 ≤ N) :
    groupedWeight N (primeInterval R) (fun _ => 1) ≤
      ∑ r ∈ primeInterval R,
        ((min (candidateLength N r)
          (candidateLength N r / 105 * sieveVolume N +
            min (sieveVolume N) (candidateLength N r % 105) + 3) : ℕ) : ℝ) := by
  classical
  rw [groupedWeight_one_eq_sum_validPairs N (primeInterval R) (by
    intro r hr
    exact (Finset.mem_filter.mp hr).2)]
  refine Finset.sum_le_sum ?_
  intro r hr
  have hrmem : r ∈ primeInterval R := hr
  rw [primeInterval, Finset.mem_filter] at hrmem
  obtain ⟨hrIco, hrprime⟩ := hrmem
  rw [Finset.mem_Ico] at hrIco
  obtain ⟨hrR, -⟩ := hrIco
  have hr11 : 11 ≤ r := le_trans hR hrR
  exact_mod_cast validPairs_card_le N r hrprime hr11

end FormalDerivativeParity
