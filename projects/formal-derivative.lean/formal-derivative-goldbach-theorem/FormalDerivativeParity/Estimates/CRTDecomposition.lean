import FormalDerivativeParity.Estimates.RemainderWeights
import Mathlib.Data.Nat.Totient

/-!
# CRT 分解：主项、带符号误差与例外项的接线

固定偶数 `N`，`I = primeInterval R`（`R ≥ 11`）。本模块把 `FixedSieveBound`
的“合并允许类后取上界”换成**按剩余类分解的 CRT 记账**：

* `allowedClasses N r`：模 `105` 的允许类 `a`，即 `a ∈ [0, 105)` 且 `sieveGood N r a`；
* `pWindow N r`：候选 `q` 经 `p = N - r q` 投影后的窗口像，`|pWindow| = X_r`；
* `crtCount N r a`：窗口中素、且 `p ≡ N (mod r)`、`p ≡ N - r a (mod 105)` 的个数；
* `crtMain`：主项 `Li(|J_r|) / φ(105 r)`；
* `crtError`：带符号误差 `crtCount - crtMain`，**不取绝对值**。

核心结论是一条可核对的 Lean 不等式：

    balancedWeight N I 1 ≤ M_I + E_I + 3 |I|,

其中

    M_I = Σ_{r∈I} Σ_{a∈A_r} Li(|J_r|) / φ(105 r),
    E_I = Σ_{r∈I} Σ_{a∈A_r} (crtCount(N, r, a) - Li(|J_r|)/φ(105 r)),

`3|I|` 是 `N - r q ∈ {3, 5, 7}` 的例外项（每个 `r` 至多 3 个）。再与
`RemainderWeights.primeWeight_ge_of_bounds` 合成：

    primeWeight ≥ L - (M_I + E_I + 3|I|) - semiprimeOutside,

以及正性判据 `primeWeight_pos_of_crt_gap` 与主项判据 `primeWeight_pos_of_main_gap`。
这把黎曼组要控制的量固定在 `E_I` 上，并且保留逐项符号；没有先取绝对值。

## 信息结构

`FixedSieveBound` 的块计数只回答“允许类里最多有多少候选”，所有剩余类被
合并后只剩一个比例常数。本模块的第一条桥把每个有效 `q` 按其 `q % 105`
分到单一剩余类 `a`（按纤维求和，不重复计数）；第二条桥把
`(p ≡ N mod r, p ≡ N - r a mod 105)` 交给同一个计数 `crtCount`。
因为 `r ≥ 11` 是素数，`gcd(r, 105) = 1`（`coprime_105_of_prime`），
两条同余条件的解在模 `105 r` 下唯一（`crt_class_unique`），所以 `crtCount`
就是黎曼组需要估计的等差数列素数计数；类数为 `φ(105 r) = 48 (r - 1)`
（`totient_105_mul`）。

`E_I` 把这些类的偏差**带符号**相加；它可能比逐项绝对值之和小，也可能不小。
这正是下一步要判断的：主项是否已经够小，还是必须依赖 `E_I` 的负向抵消。

## 范围

本模块不证明 `L`，不估计 `M_I` 的渐近大小，也不控制 `E_I` 或
`semiprimeOutside`。`Li` 作为参数传入，本包不证明 PNT/GRH。
它只把“按剩余类分解的区间估计 + 误差读数”接成一条 Lean 不等式。
-/

namespace FormalDerivativeParity

open scoped BigOperators

/-- 候选 `q` 经 `p = N - r q` 投影后的窗口像（`q ∈ sieveRange N r`）。 -/
def pWindow (N r : ℕ) : Finset ℕ :=
  (sieveRange N r).image (fun q => N - r * q)

/-- 模 `105` 的允许类：`a ∈ [0, 105)` 且 `sieveGood N r a`。 -/
def allowedClasses (N r : ℕ) : Finset ℕ :=
  (Finset.range 105).filter (fun a => sieveGood N r a)

/-- 第 `a` 类的 CRT 计数：窗口像中素、`p ≡ N (mod r)`、`p ≡ N - r a (mod 105)`。 -/
def crtCount (N r a : ℕ) : ℕ :=
  ((pWindow N r).filter
    (fun p => p.Prime ∧ p % r = N % r ∧ p % 105 = (N - r * a) % 105)).card

/-- 主项：`Li(|J_r|) / φ(105 r)`。`Li` 作为参数传入，本包不证明 PNT/GRH。 -/
noncomputable def crtMain (Li : ℕ → ℝ) (X m : ℕ) : ℝ :=
  Li X / (Nat.totient m : ℝ)

/-- 带符号误差：实际计数减主项，**不取绝对值**。 -/
noncomputable def crtError (Li : ℕ → ℝ) (N r a : ℕ) : ℝ :=
  (crtCount N r a : ℝ) - crtMain Li (pWindow N r).card (105 * r)

/-- 主项总和 `M_I = Σ_{r∈I} Σ_{a∈A_r} Li(|J_r|)/φ(105r)`。 -/
noncomputable def crtMainSum (Li : ℕ → ℝ) (N R : ℕ) : ℝ :=
  ∑ r ∈ primeInterval R,
    ∑ _a ∈ allowedClasses N r, crtMain Li (pWindow N r).card (105 * r)

/-- 带符号误差总和 `E_I = Σ_{r∈I} Σ_{a∈A_r} (crtCount - Li/φ)`。 -/
noncomputable def crtErrorSum (Li : ℕ → ℝ) (N R : ℕ) : ℝ :=
  ∑ r ∈ primeInterval R, ∑ a ∈ allowedClasses N r, crtError Li N r a

/-- `r ≥ 11` 的素数都与 `105 = 3 · 5 · 7` 互素。 -/
theorem coprime_105_of_prime {r : ℕ} (hr : r.Prime) (hr11 : 11 ≤ r) :
    Nat.Coprime 105 r := by
  have hnot : ¬ r ∣ 105 := by
    intro hdvd
    have h : r ∣ 3 * 5 * 7 := by
      have h' : 3 * 5 * 7 = 105 := by norm_num
      rw [h']
      exact hdvd
    rcases hr.dvd_mul.mp h with h35 | h7
    · rcases hr.dvd_mul.mp h35 with h3 | h5
      · have hEq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h3
        omega
      · have hEq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h5
        omega
    · have hEq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h7
      omega
  exact ((hr.coprime_iff_not_dvd).mpr hnot).symm

/-- 模数从 `105` 扩到 `105 r` 后，剩余类数满足 `φ(105 r) = 48 (r - 1)`。 -/
theorem totient_105_mul {r : ℕ} (hr : r.Prime) (hr11 : 11 ≤ r) :
    Nat.totient (105 * r) = 48 * (r - 1) := by
  rw [Nat.totient_mul (coprime_105_of_prime hr hr11), Nat.totient_prime hr]
  have h105 : Nat.totient 105 = 48 := by decide
  rw [h105]

/-- 两条同余条件的解在模 `105 r` 下唯一：这是 CRT 合并的“单类”部分。 -/
theorem crt_class_unique {N r a p1 p2 : ℕ} (hr : r.Prime) (hr11 : 11 ≤ r)
    (h1r : p1 % r = N % r) (h1105 : p1 % 105 = (N - r * a) % 105)
    (h2r : p2 % r = N % r) (h2105 : p2 % 105 = (N - r * a) % 105) :
    p1 ≡ p2 [MOD 105 * r] := by
  have hmodr : p1 ≡ p2 [MOD r] := h1r.trans h2r.symm
  have hmod105 : p1 ≡ p2 [MOD 105] := h1105.trans h2105.symm
  exact (Nat.modEq_and_modEq_iff_modEq_mul (coprime_105_of_prime hr hr11)).mp
    ⟨hmod105, hmodr⟩

/-- 窗口像的大小就是候选长度 `X_r`：投影 `q ↦ N - r q` 在候选区间上单射。 -/
theorem pWindow_card {N r : ℕ} (hr : 0 < r) :
    (pWindow N r).card = candidateLength N r := by
  classical
  have hinj : Set.InjOn (fun q => N - r * q) ((sieveRange N r : Finset ℕ) : Set ℕ) := by
    intro q1 hq1 q2 hq2 heq
    rw [Finset.mem_coe, sieveRange, Finset.mem_Ioc] at hq1 hq2
    obtain ⟨-, hq1le⟩ := hq1
    obtain ⟨-, hq2le⟩ := hq2
    have h1 : q1 * r ≤ N - 2 := (Nat.le_div_iff_mul_le hr).mp hq1le
    have h2 : q2 * r ≤ N - 2 := (Nat.le_div_iff_mul_le hr).mp hq2le
    have hle1 : r * q1 ≤ N := by rw [mul_comm]; omega
    have hle2 : r * q2 ≤ N := by rw [mul_comm]; omega
    have heq'' : N - r * q1 = N - r * q2 := heq
    have heq' : r * q1 = r * q2 := by
      calc r * q1 = N - (N - r * q1) := (Nat.sub_sub_self hle1).symm
        _ = N - (N - r * q2) := by rw [heq'']
        _ = r * q2 := Nat.sub_sub_self hle2
    exact Nat.eq_of_mul_eq_mul_left hr heq'
  rw [pWindow, Finset.card_image_of_injOn hinj, sieveRange, Nat.card_Ioc, candidateLength]

/-- `sieveGood` 的 `q % 105` 落在模 `105` 的允许类集合中。 -/
theorem sieveGood_mod_mem_allowedClasses {N r q : ℕ} (hg : sieveGood N r q) :
    q % 105 ∈ allowedClasses N r := by
  have hlt : r * q < N := sieveGood_lt hg
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt q (by norm_num)), ?_⟩
  intro ℓ hℓ
  obtain ⟨hqne, hlin⟩ := hg ℓ hℓ
  have hℓdvd : ℓ ∣ 105 := by
    have hspec : ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7 := by simpa [sievePrimes] using hℓ
    rcases hspec with rfl | rfl | rfl <;> norm_num
  constructor
  · rwa [Nat.mod_mod_of_dvd q hℓdvd]
  · have hle : r * (q % 105) ≤ r * q := by
      apply Nat.mul_le_mul_left
      exact Nat.mod_le q 105
    have hqdecomp : q % 105 + 105 * (q / 105) = q := Nat.mod_add_div q 105
    have hmul : r * (q % 105) + (r * (q / 105)) * 105 = r * q := by
      calc r * (q % 105) + (r * (q / 105)) * 105
          = r * (q % 105) + r * (105 * (q / 105)) := by ring
        _ = r * (q % 105 + 105 * (q / 105)) := by ring
        _ = r * q := by rw [hqdecomp]
    have hdecomp : N - r * (q % 105) =
        (N - r * q) + (r * (q / 105)) * 105 := by
      omega
    obtain ⟨k, hk⟩ := hℓdvd
    have hrewrite : (r * (q / 105)) * 105 = ((r * (q / 105)) * k) * ℓ := by
      rw [hk]
      ring
    rw [hdecomp, hrewrite, Nat.add_mul_mod_self_right]
    exact hlin

/-- `r q ≤ N` 时，`(N - r q) % r = N % r`。 -/
theorem sub_mul_mod_right {N r q : ℕ} (h : r * q ≤ N) :
    (N - r * q) % r = N % r := by
  have hdecomp : N = (N - r * q) + q * r := by
    rw [mul_comm q r]
    omega
  conv_rhs => rw [hdecomp]
  exact (Nat.add_mul_mod_self_right (N - r * q) q r).symm

/-- `q ≡ a (mod 105)`、`r q ≤ N` 时，`(N - r q) % 105 = (N - r a) % 105`。 -/
theorem sub_mul_mod_105 {N r q a : ℕ} (ha : q % 105 = a) (h : r * q ≤ N) :
    (N - r * q) % 105 = (N - r * a) % 105 := by
  have hq : q = a + 105 * (q / 105) := by
    conv_lhs => rw [← Nat.mod_add_div q 105]
    rw [ha]
  have hmul : r * q = r * a + (r * (q / 105)) * 105 := by
    conv_lhs => rw [hq]
    ring
  have hle : r * a ≤ r * q := by
    rw [hmul]
    exact Nat.le_add_right _ _
  have hdecomp : N - r * a = (N - r * q) + (r * (q / 105)) * 105 := by
    omega
  rw [hdecomp, Nat.add_mul_mod_self_right]

/-- 每个剩余类 `a` 的有效项注入到 `crtCount N r a`（`q ↦ N - r q`）。 -/
theorem goodFiber_card_le_crtCount (N r a : ℕ) (hr : r.Prime) :
    (((validPairs N r).filter (fun q => sieveGood N r q)).filter
        (fun q => q % 105 = a)).card ≤ crtCount N r a := by
  classical
  have hmaps : ∀ q ∈ ((validPairs N r).filter (fun q => sieveGood N r q)).filter
      (fun q => q % 105 = a),
      N - r * q ∈ (pWindow N r).filter
        (fun p => p.Prime ∧ p % r = N % r ∧ p % 105 = (N - r * a) % 105) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_filter] at hq
    obtain ⟨⟨hqv, hg⟩, hqa⟩ := hq
    rw [validPairs, Finset.mem_filter, sieveRange, Finset.mem_Ioc] at hqv
    obtain ⟨⟨hrq, hqle⟩, -, hpqprime⟩ := hqv
    have hqrle : q * r ≤ N - 2 := (Nat.le_div_iff_mul_le hr.pos).mp hqle
    have hleN : r * q ≤ N := by rw [mul_comm]; omega
    refine Finset.mem_filter.mpr ⟨?_, hpqprime, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨q, Finset.mem_Ioc.mpr ⟨hrq, hqle⟩, rfl⟩
    · exact sub_mul_mod_right hleN
    · exact sub_mul_mod_105 hqa hleN
  have hinj : Set.InjOn (fun q => N - r * q)
      (((validPairs N r).filter (fun q => sieveGood N r q)).filter
        (fun q => q % 105 = a) : Set ℕ) := by
    intro q1 hq1 q2 hq2 heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hq1 hq2
    obtain ⟨⟨hq1v, -⟩, -⟩ := hq1
    obtain ⟨⟨hq2v, -⟩, -⟩ := hq2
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
  exact Finset.card_le_card_of_injOn (fun q => N - r * q) hmaps hinj

/-- 筛后有效项按 `q % 105` 分到允许类，逐类被 `crtCount` 控制。 -/
theorem good_card_le_sum_crtCount (N r : ℕ) (hr : r.Prime) :
    ((validPairs N r).filter (fun q => sieveGood N r q)).card ≤
      ∑ a ∈ allowedClasses N r, crtCount N r a := by
  classical
  have hmaps : Set.MapsTo (fun q => q % 105)
      (((validPairs N r).filter (fun q => sieveGood N r q) : Finset ℕ) : Set ℕ)
      (allowedClasses N r) := by
    intro q hq
    rw [Finset.mem_coe, Finset.mem_filter] at hq
    exact sieveGood_mod_mem_allowedClasses hq.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_le_sum fun a _ => goodFiber_card_le_crtCount N r a hr

/-- 单个 `r` 的有效项总数被允许类计数之和加 `3`（例外项）控制。 -/
theorem validPairs_card_le_sum_crtCount (N r : ℕ) (hr : r.Prime) (hr11 : 11 ≤ r) :
    (validPairs N r).card ≤ (∑ a ∈ allowedClasses N r, crtCount N r a) + 3 := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := validPairs N r) (p := fun q => sieveGood N r q)
  have hgood := good_card_le_sum_crtCount N r hr
  have hbad := badValidPairs_card_le N r hr hr11
  rw [← hsplit]
  exact add_le_add hgood hbad

/-- 逐类记账：`crtCount = 主项 + 带符号误差`。 -/
theorem crtCount_eq_main_add_error (Li : ℕ → ℝ) (N r a : ℕ) :
    (crtCount N r a : ℝ) =
      crtMain Li (pWindow N r).card (105 * r) + crtError Li N r a := by
  unfold crtError
  ring

/-- **CRT 分解上界**：平衡半素数组被主项、带符号误差与例外项 `3|I|` 控制。 -/
theorem balancedWeight_le_crt (N R : ℕ) (hR : 11 ≤ R) (_hN : (2 * R) ^ 2 ≤ N)
    (Li : ℕ → ℝ) :
    balancedWeight N (primeInterval R) (fun _ => 1) ≤
      crtMainSum Li N R + crtErrorSum Li N R + 3 * ((primeInterval R).card : ℝ) := by
  classical
  rw [balancedWeight_eq_groupedWeight,
    groupedWeight_one_eq_sum_validPairs N (primeInterval R) (by
      intro r hr
      exact (Finset.mem_filter.mp hr).2)]
  have hterm : ∀ r ∈ primeInterval R,
      (((∑ a ∈ allowedClasses N r, crtCount N r a : ℕ) : ℝ) + 3) =
        (∑ a ∈ allowedClasses N r, crtMain Li (pWindow N r).card (105 * r)) +
          (∑ a ∈ allowedClasses N r, crtError Li N r a) + 3 := by
    intro r _
    have hsum : (∑ a ∈ allowedClasses N r, (crtCount N r a : ℝ)) =
        ∑ a ∈ allowedClasses N r,
          (crtMain Li (pWindow N r).card (105 * r) + crtError Li N r a) := by
      apply Finset.sum_congr rfl
      intro a _
      exact crtCount_eq_main_add_error Li N r a
    rw [Nat.cast_sum, hsum, Finset.sum_add_distrib]
  calc ∑ r ∈ primeInterval R, ((validPairs N r).card : ℝ)
      ≤ ∑ r ∈ primeInterval R,
          (((∑ a ∈ allowedClasses N r, crtCount N r a : ℕ) : ℝ) + 3) := by
        apply Finset.sum_le_sum
        intro r hr
        have hrprime : r.Prime := (Finset.mem_filter.mp hr).2
        have hrR : R ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
        have hcard := validPairs_card_le_sum_crtCount N r hrprime (le_trans hR hrR)
        have hcast : ((validPairs N r).card : ℝ) ≤
            ((∑ a ∈ allowedClasses N r, crtCount N r a) + 3 : ℕ) := by
          exact_mod_cast hcard
        calc ((validPairs N r).card : ℝ) ≤ _ := hcast
          _ = ((∑ a ∈ allowedClasses N r, crtCount N r a : ℕ) : ℝ) + 3 := by
            push_cast
            ring
    _ = ∑ r ∈ primeInterval R,
          ((∑ a ∈ allowedClasses N r, crtMain Li (pWindow N r).card (105 * r)) +
            (∑ a ∈ allowedClasses N r, crtError Li N r a) + 3) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact hterm r hr
    _ = crtMainSum Li N R + crtErrorSum Li N R +
          3 * ((primeInterval R).card : ℝ) := by
        rw [crtMainSum, crtErrorSum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul]
        ring

/-- **把 CRT 分解代入判定定理**：`M_I + E_I + 3|I|` 直接进入素数余项下界。 -/
theorem primeWeight_ge_of_crt (N R : ℕ) (hR : 11 ≤ R) (hN : (2 * R) ^ 2 ≤ N)
    (Li : ℕ → ℝ) (L : ℝ) (hL : L ≤ oneTwoWeight N (fun _ => 1)) :
    L - (crtMainSum Li N R + crtErrorSum Li N R +
        3 * ((primeInterval R).card : ℝ)) -
        semiprimeOutside N (primeInterval R) (fun _ => 1) ≤
      primeRemainderWeight N (fun _ => 1) := by
  have hbal := balancedWeight_le_crt N R hR hN Li
  exact primeWeight_ge_of_bounds (I := primeInterval R) (w := fun _ => 1) (L := L)
    (Ubal := crtMainSum Li N R + crtErrorSum Li N R +
      3 * ((primeInterval R).card : ℝ))
    (Uout := semiprimeOutside N (primeInterval R) (fun _ => 1))
    hL hbal le_rfl

/-- 半素数余项整体上界：平衡组用 CRT 主项与带符号误差，其余部分保持
`semiprimeOutside`。 -/
theorem semiprimeRemainderWeight_le_crt (N R : ℕ) (hR : 11 ≤ R)
    (hN : (2 * R) ^ 2 ≤ N) (Li : ℕ → ℝ) :
    semiprimeRemainderWeight N (fun _ => 1) ≤
      crtMainSum Li N R + crtErrorSum Li N R + 3 * ((primeInterval R).card : ℝ) +
        semiprimeOutside N (primeInterval R) (fun _ => 1) := by
  rw [semiprime_eq_balanced_add_outside N (primeInterval R) (fun _ => 1)]
  have hbal := balancedWeight_le_crt N R hR hN Li
  linarith

/-- **正性判据**：若主项、带符号误差、例外项与平衡组外半素数之和仍小于
总下界 `L`，则素数余项权重为正。这里是黎曼组需要控制的精确缺口。 -/
theorem primeWeight_pos_of_crt_gap (N R : ℕ) (hR : 11 ≤ R)
    (hN : (2 * R) ^ 2 ≤ N) (Li : ℕ → ℝ) (L : ℝ)
    (hL : L ≤ oneTwoWeight N (fun _ => 1))
    (hgap : crtMainSum Li N R + crtErrorSum Li N R +
        3 * ((primeInterval R).card : ℝ) +
        semiprimeOutside N (primeInterval R) (fun _ => 1) < L) :
    0 < primeRemainderWeight N (fun _ => 1) := by
  have h := primeWeight_ge_of_crt N R hR hN Li L hL
  linarith

/-- **主项判据**：若 `M_I + 3|I| + semiprimeOutside < L`，且总带符号误差
`E_I ≤ 0`，则正性成立。反之，若连 `E_I = 0` 都不够（即
`M_I + 3|I| + semiprimeOutside ≥ L`），则任何非负误差都无法救回结论，
必须依赖 `E_I < 0` 的负向偏置。这条定理把“误差太大”与“主项不够”
两种情形在 Lean 中分开。 -/
theorem primeWeight_pos_of_main_gap (N R : ℕ) (hR : 11 ≤ R)
    (hN : (2 * R) ^ 2 ≤ N) (Li : ℕ → ℝ) (L : ℝ)
    (hL : L ≤ oneTwoWeight N (fun _ => 1))
    (hmain : crtMainSum Li N R + 3 * ((primeInterval R).card : ℝ) +
        semiprimeOutside N (primeInterval R) (fun _ => 1) < L)
    (herr : crtErrorSum Li N R ≤ 0) :
    0 < primeRemainderWeight N (fun _ => 1) := by
  have h := primeWeight_ge_of_crt N R hR hN Li L hL
  linarith

/-- **缺口的归因**：若 `L` 不超过主项、例外项与平衡组外半素数之和，则任何
非负的总误差都不能留下正余量；此时必须依赖 `E_I < 0`。与
`primeWeight_pos_of_main_gap` 合起来，把“主项不够”与“误差太大”分开。 -/
theorem crt_needs_negative_error (N R : ℕ) (Li : ℕ → ℝ) (L : ℝ)
    (hmain : L ≤ crtMainSum Li N R + 3 * ((primeInterval R).card : ℝ) +
      semiprimeOutside N (primeInterval R) (fun _ => 1))
    (herr : 0 ≤ crtErrorSum Li N R) :
    L ≤ crtMainSum Li N R + crtErrorSum Li N R +
      3 * ((primeInterval R).card : ℝ) +
      semiprimeOutside N (primeInterval R) (fun _ => 1) := by
  linarith

end FormalDerivativeParity
