import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import FormalDerivativeCollatz.Word

/-!
# 分支可实现性：同余算术

单步条件 `v₂(3n+1) = a` 恰由模 `2^{a+1}` 的一个奇剩余类实现；沿分支词递推，
每个正指数词恰由模 `2^{S_r+1}` 的一个奇剩余类实现。

要点是「恰」：每一步除完后必须为奇数。只检验末端分子能被 `2^{S_r}` 整除，
会把多除一次的另一条分支也算进来。这里的证据全部来自同余算术，
与 `Marked` 中的形式导数无关：形式读数给出 `B`，可实现性给出剩余类，二者缺一不可。
-/

namespace FormalDerivativeCollatz

/-! ## 基本算术 -/

/-- `2^a` 与 `3` 互素。 -/
theorem coprime_two_pow_three (a : ℕ) : Nat.Coprime (2 ^ a) 3 := by
  have h : Nat.Coprime 2 3 := by decide
  simpa using h.pow a 1

/-- 奇数在偶模下的同余仍是奇数。 -/
theorem odd_of_modEq_odd {x c M : ℕ} (hM : 2 ∣ M) (hc : Odd c) (h : x ≡ c [MOD M]) :
    Odd x := by
  obtain ⟨k, rfl⟩ := hM
  have h2 : x ≡ c [MOD 2] := Nat.ModEq.of_mul_right k h
  rw [Nat.ModEq] at h2
  rw [Nat.odd_iff] at hc ⊢
  omega

/-- 与模数互素的因子可以从同余两边约去。 -/
theorem modEq_of_mul_left_cancel {n a b c : ℕ} (hcop : Nat.Coprime c n)
    (h : c * a ≡ c * b [MOD n]) : a ≡ b [MOD n] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  have h' : (n : ℤ) ∣ ((b : ℤ) - (a : ℤ)) * (c : ℤ) := by
    rw [Int.natCast_mul, Int.natCast_mul] at h
    convert h using 2
    ring
  have hgcd : Int.gcd (n : ℤ) (c : ℤ) = 1 := by
    rw [Int.gcd_def]
    simpa [Nat.Coprime, Nat.gcd_comm] using hcop
  exact Int.dvd_of_dvd_mul_left_of_gcd_one h' hgcd

/-- 偶指数时 `3 ∣ 2^a - 1`。 -/
theorem three_dvd_two_pow_sub_one_of_even {a : ℕ} (ha : a % 2 = 0) :
    3 ∣ 2 ^ a - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := by
    refine ⟨a / 2, ?_⟩
    omega
  have h4 : (4 : ℕ) ^ k ≡ (1 : ℕ) ^ k [MOD 3] :=
    (show (4 : ℕ) ≡ 1 [MOD 3] from by decide).pow k
  rw [one_pow] at h4
  have hpow : 2 ^ (2 * k) = 4 ^ k := by
    rw [pow_mul]
    norm_num
  rw [hpow]
  have hle : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
  exact (Nat.modEq_iff_dvd' hle).mp h4.symm

/-- 奇指数时 `3 ∣ 5 * 2^a - 1`。 -/
theorem three_dvd_five_mul_two_pow_sub_one_of_odd {a : ℕ} (ha : a % 2 = 1) :
    3 ∣ 5 * 2 ^ a - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := by
    refine ⟨a / 2, ?_⟩
    omega
  have h4 : (4 : ℕ) ^ k ≡ (1 : ℕ) ^ k [MOD 3] :=
    (show (4 : ℕ) ≡ 1 [MOD 3] from by decide).pow k
  rw [one_pow] at h4
  have hmul : 10 * 4 ^ k ≡ 1 [MOD 3] := by
    have h10 : (10 : ℕ) ≡ 1 [MOD 3] := by decide
    simpa using h10.mul h4
  have hpow : 5 * 2 ^ (2 * k + 1) = 10 * 4 ^ k := by
    rw [pow_succ, pow_mul]
    ring
  rw [hpow]
  have hle : 1 ≤ 10 * 4 ^ k := by
    have h4pos : 0 < 4 ^ k := by positivity
    omega
  exact (Nat.modEq_iff_dvd' hle).mp hmul.symm

/-- 模 3 的逆：`2^a * inv3 a ≡ 1 [MOD 3]`。 -/
def inv3 (a : ℕ) : ℕ := if a % 2 = 0 then 1 else 2

theorem two_pow_mul_inv3_modEq (a : ℕ) : 2 ^ a * inv3 a ≡ 1 [MOD 3] := by
  unfold inv3
  by_cases ha : a % 2 = 0
  · rw [if_pos ha, mul_one]
    have hd : 3 ∣ 2 ^ a - 1 := three_dvd_two_pow_sub_one_of_even ha
    have hle : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
    exact ((Nat.modEq_iff_dvd' hle).mpr hd).symm
  · rw [if_neg ha]
    have hodd : a % 2 = 1 := by omega
    have h5 : 3 ∣ 5 * 2 ^ a - 1 := three_dvd_five_mul_two_pow_sub_one_of_odd hodd
    have hle : 1 ≤ 5 * 2 ^ a := by
      have h2pos : 0 < 2 ^ a := Nat.two_pow_pos a
      omega
    have h5m : 5 * 2 ^ a ≡ 1 [MOD 3] := ((Nat.modEq_iff_dvd' hle).mpr h5).symm
    have h52 : (5 : ℕ) ≡ 2 [MOD 3] := by decide
    have hstep : 2 * 2 ^ a ≡ 5 * 2 ^ a [MOD 3] := by
      have := (h52.symm.mul (Nat.ModEq.refl (2 ^ a)))
      simpa [mul_comm] using this
    calc 2 ^ a * 2 = 2 * 2 ^ a := by ring
      _ ≡ 5 * 2 ^ a [MOD 3] := hstep
      _ ≡ 1 [MOD 3] := h5m

/-! ## 单步实现类 -/

/-- 单步实现类的代表，取值在 `[0, 2^{a+1})`。 -/
def stepClass (a : ℕ) : ℕ :=
  if a % 2 = 0 then (2 ^ a - 1) / 3 else (5 * 2 ^ a - 1) / 3

/-- 单步实现类的关键恒等式：`3·c + 1 = 2^a·o`，其中 `o` 为奇数。 -/
theorem stepClass_spec (a : ℕ) :
    ∃ o : ℕ, Odd o ∧ 3 * stepClass a + 1 = 2 ^ a * o := by
  by_cases ha : a % 2 = 0
  · refine ⟨1, odd_one, ?_⟩
    unfold stepClass
    rw [if_pos ha]
    have hd : 3 ∣ 2 ^ a - 1 := three_dvd_two_pow_sub_one_of_even ha
    have h : 3 * ((2 ^ a - 1) / 3) = 2 ^ a - 1 := Nat.mul_div_cancel' hd
    have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
    omega
  · refine ⟨5, by norm_num, ?_⟩
    unfold stepClass
    rw [if_neg ha]
    have hodd : a % 2 = 1 := by omega
    have hd : 3 ∣ 5 * 2 ^ a - 1 := three_dvd_five_mul_two_pow_sub_one_of_odd hodd
    have h : 3 * ((5 * 2 ^ a - 1) / 3) = 5 * 2 ^ a - 1 := Nat.mul_div_cancel' hd
    have hpos : 1 ≤ 5 * 2 ^ a := by
      have h2pos : 0 < 2 ^ a := Nat.two_pow_pos a
      omega
    rw [show (2 : ℕ) ^ a * 5 = 5 * 2 ^ a from by ring]
    omega

/-- 单步实现类落在 `[0, 2^{a+1})`。 -/
theorem stepClass_lt (a : ℕ) : stepClass a < 2 ^ (a + 1) := by
  unfold stepClass
  by_cases ha : a % 2 = 0
  · rw [if_pos ha]
    have h1 : (2 ^ a - 1) / 3 ≤ 2 ^ a - 1 := Nat.div_le_self _ _
    have h2 : 2 ^ a - 1 < 2 ^ (a + 1) := by
      rw [pow_succ]
      have : 0 < 2 ^ a := Nat.two_pow_pos a
      omega
    omega
  · rw [if_neg ha]
    have h2 : 5 * 2 ^ a - 1 < 3 * 2 ^ (a + 1) := by
      rw [pow_succ]
      have : 0 < 2 ^ a := Nat.two_pow_pos a
      omega
    exact (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)).mpr (by omega)

/-- 单步实现类是奇数。 -/
theorem stepClass_odd (a : ℕ) (ha : 0 < a) : Odd (stepClass a) := by
  obtain ⟨o, ho, hspec⟩ := stepClass_spec a
  have hdvd : 2 ∣ 2 ^ a * o := by
    have h2 : 2 ∣ 2 ^ a := by
      have := pow_dvd_pow 2 ha
      simpa using this
    exact Dvd.dvd.mul_right h2 o
  have hEven : Even (2 ^ a * o) := even_iff_two_dvd.mpr hdvd
  have h3c : Odd (3 * stepClass a) := by
    rw [Nat.odd_iff]
    have he : (3 * stepClass a + 1) % 2 = 0 := by
      rw [← Nat.even_iff]
      rw [hspec]
      exact hEven
    omega
  obtain ⟨k, hk⟩ := h3c
  exact ⟨k - stepClass a, by omega⟩

/-- 单步实现类：`2^a ∣ 3n+1` 且商为奇数，恰是一个模 `2^{a+1}` 的奇剩余类。 -/
theorem singleStep_class (a : ℕ) (ha : 0 < a) :
    stepClass a < 2 ^ (a + 1) ∧ Odd (stepClass a) ∧
      ∀ n, (2 ^ a ∣ 3 * n + 1 ∧ Odd ((3 * n + 1) / 2 ^ a)) ↔
        n ≡ stepClass a [MOD 2 ^ (a + 1)] := by
  refine ⟨stepClass_lt a, stepClass_odd a ha, ?_⟩
  intro n
  obtain ⟨o, ho, hspec⟩ := stepClass_spec a
  have h2alt : 2 ^ a < 2 ^ (a + 1) := by
    rw [pow_succ]
    have : 0 < 2 ^ a := Nat.two_pow_pos a
    omega
  have hmodC : (3 * stepClass a + 1) % 2 ^ (a + 1) = 2 ^ a := by
    obtain ⟨t, ht⟩ := ho
    have ho2 : o = 2 * t + 1 := by omega
    have h1 : 3 * stepClass a + 1 = 2 ^ (a + 1) * t + 2 ^ a := by
      rw [hspec, ho2, pow_succ]
      ring
    rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt h2alt]
  constructor
  · rintro ⟨hdiv, hoddq⟩
    obtain ⟨t, ht⟩ := hoddq
    have h3n : 3 * n + 1 = 2 ^ a * (2 * t + 1) := by
      have hs : (3 * n + 1) / 2 ^ a = 2 * t + 1 := ht
      calc 3 * n + 1 = (3 * n + 1) / 2 ^ a * 2 ^ a := (Nat.div_mul_cancel hdiv).symm
        _ = 2 ^ a * ((3 * n + 1) / 2 ^ a) := by ring
        _ = 2 ^ a * (2 * t + 1) := by rw [hs]
    have hmod : (3 * n + 1) % 2 ^ (a + 1) = 2 ^ a := by
      have h1 : 3 * n + 1 = 2 ^ (a + 1) * t + 2 ^ a := by
        rw [h3n, pow_succ]
        ring
      rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt h2alt]
    have h1 : 3 * n + 1 ≡ 2 ^ a [MOD 2 ^ (a + 1)] := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt h2alt]
      exact hmod
    have h2 : 3 * stepClass a + 1 ≡ 2 ^ a [MOD 2 ^ (a + 1)] := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt h2alt]
      exact hmodC
    have h3 : 3 * n + 1 ≡ 3 * stepClass a + 1 [MOD 2 ^ (a + 1)] := h1.trans h2.symm
    exact modEq_of_mul_left_cancel (coprime_two_pow_three (a + 1)).symm
      (Nat.ModEq.add_right_cancel' 1 h3)
  · intro hn
    have hmod : (3 * n + 1) % 2 ^ (a + 1) = 2 ^ a := by
      have h : 3 * n + 1 ≡ 2 ^ a [MOD 2 ^ (a + 1)] := by
        have h2 : 3 * stepClass a + 1 ≡ 2 ^ a [MOD 2 ^ (a + 1)] := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt h2alt]
          exact hmodC
        exact ((hn.mul_left 3).add_right 1).trans h2
      rw [Nat.ModEq] at h
      rwa [Nat.mod_eq_of_lt h2alt] at h
    obtain ⟨q, hq⟩ : ∃ q, 3 * n + 1 = 2 ^ (a + 1) * q + 2 ^ a := by
      refine ⟨(3 * n + 1) / 2 ^ (a + 1), ?_⟩
      have hdm : 2 ^ (a + 1) * ((3 * n + 1) / 2 ^ (a + 1)) + 2 ^ a = 3 * n + 1 := by
        simpa [hmod] using Nat.div_add_mod (3 * n + 1) (2 ^ (a + 1))
      exact hdm.symm
    have h3n : 3 * n + 1 = 2 ^ a * (2 * q + 1) := by
      rw [hq, pow_succ]
      ring
    constructor
    · exact ⟨2 * q + 1, h3n⟩
    · have hquot : (3 * n + 1) / 2 ^ a = 2 * q + 1 := by
        rw [h3n]
        exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)
      rw [hquot]
      exact ⟨q, rfl⟩

/-! ## 沿分支词递推 -/

/-- 尾部实现类向前的拉回。

若尾部 `w` 的实现集合是模 `M' = 2^{S(w)+1}` 的一个奇剩余类 `c'`，
则 `a :: w` 的实现集合是模 `2^{S(w)+1+a}` 的一个奇剩余类。

构造用 CRT：先取同时满足 `x ≡ c' (mod M')` 与 `2^a x ≡ 1 (mod 3)` 的 `x₀`，
再令新类为 `(2^a x₀ - 1)/3`。`2^a x ≡ 1 (mod 3)` 正是「`n` 是整数」这一步
所需的独立整除信息。 -/
theorem realizes_cons_class (a : ℕ) (ha : 0 < a) (w : List ℕ)
    (c' : ℕ) (hc'lt : c' < 2 ^ (w.sum + 1)) (hc'odd : Odd c')
    (hc' : ∀ x, Realizes w x ↔ x ≡ c' [MOD 2 ^ (w.sum + 1)]) :
    ∃ c : ℕ, c < 2 ^ (w.sum + 1 + a) ∧ Odd c ∧
      ∀ n, Realizes (a :: w) n ↔ n ≡ c [MOD 2 ^ (w.sum + 1 + a)] := by
  classical
  have hM'cop : Nat.Coprime (2 ^ (w.sum + 1)) 3 := coprime_two_pow_three _
  have hM'even : 2 ∣ 2 ^ (w.sum + 1) := by
    have h := pow_dvd_pow 2 (show 1 ≤ w.sum + 1 by omega)
    simpa using h
  let x₀ : ℕ := ↑(Nat.chineseRemainder hM'cop c' (inv3 a))
  have hx₀M' : x₀ ≡ c' [MOD 2 ^ (w.sum + 1)] :=
    (Nat.chineseRemainder hM'cop c' (inv3 a)).prop.1
  have hx₀3 : x₀ ≡ inv3 a [MOD 3] :=
    (Nat.chineseRemainder hM'cop c' (inv3 a)).prop.2
  have hx₀lt : x₀ < 2 ^ (w.sum + 1) * 3 :=
    Nat.chineseRemainder_lt_mul hM'cop c' (inv3 a) (by positivity) (by norm_num)
  have hmx₀ : 2 ^ a * x₀ ≡ 1 [MOD 3] :=
    (hx₀3.mul_left (2 ^ a)).trans (two_pow_mul_inv3_modEq a)
  have hx₀odd : Odd x₀ := odd_of_modEq_odd hM'even hc'odd hx₀M'
  have hc'pos : 0 < c' := by
    have h2 := hc'odd
    rw [Nat.odd_iff] at h2
    omega
  have hx₀pos : 0 < x₀ := by
    by_contra h
    have h0 : x₀ = 0 := Nat.eq_zero_of_not_pos h
    rw [h0, Nat.ModEq, Nat.zero_mod] at hx₀M'
    have hmod : c' % 2 ^ (w.sum + 1) = 0 := hx₀M'.symm
    have hdvd : 2 ^ (w.sum + 1) ∣ c' := Nat.dvd_of_mod_eq_zero hmod
    have hzero := Nat.eq_zero_of_dvd_of_lt hdvd hc'lt
    omega
  have h3dvd : 3 ∣ 2 ^ a * x₀ - 1 := by
    have hle : 1 ≤ 2 ^ a * x₀ := by
      have hpos : 0 < 2 ^ a * x₀ := Nat.mul_pos (Nat.two_pow_pos a) hx₀pos
      omega
    exact (Nat.modEq_iff_dvd' hle).mp hmx₀.symm
  have hspec : 3 * ((2 ^ a * x₀ - 1) / 3) + 1 = 2 ^ a * x₀ := by
    have h : 3 * ((2 ^ a * x₀ - 1) / 3) = 2 ^ a * x₀ - 1 := Nat.mul_div_cancel' h3dvd
    have hle : 1 ≤ 2 ^ a * x₀ := by
      have hpos : 0 < 2 ^ a * x₀ := Nat.mul_pos (Nat.two_pow_pos a) hx₀pos
      omega
    omega
  have hlt : (2 ^ a * x₀ - 1) / 3 < 2 ^ (w.sum + 1 + a) := by
    have hpow : 2 ^ (w.sum + 1 + a) = 2 ^ a * 2 ^ (w.sum + 1) := by
      rw [show w.sum + 1 + a = a + (w.sum + 1) from by omega, pow_add]
    rw [hpow]
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)]
    have h1 : 2 ^ a * x₀ < 2 ^ a * (2 ^ (w.sum + 1) * 3) :=
      Nat.mul_lt_mul_of_pos_left hx₀lt (Nat.two_pow_pos a)
    have h2 : 2 ^ a * x₀ - 1 < 2 ^ a * (2 ^ (w.sum + 1) * 3) :=
      lt_of_le_of_lt (Nat.sub_le _ _) h1
    calc 2 ^ a * x₀ - 1 < 2 ^ a * (2 ^ (w.sum + 1) * 3) := h2
      _ = 2 ^ a * 2 ^ (w.sum + 1) * 3 := by ring
  have hodd : Odd ((2 ^ a * x₀ - 1) / 3) := by
    have hEven : Even (2 ^ a * x₀) := by
      have h2 : 2 ∣ 2 ^ a * x₀ := by
        have hd : 2 ∣ 2 ^ a := by
          have := pow_dvd_pow 2 ha
          simpa using this
        exact Dvd.dvd.mul_right hd x₀
      exact even_iff_two_dvd.mpr h2
    have h3c : Odd (3 * ((2 ^ a * x₀ - 1) / 3)) := by
      rw [Nat.odd_iff]
      have he : (3 * ((2 ^ a * x₀ - 1) / 3) + 1) % 2 = 0 := by
        rw [← Nat.even_iff, hspec]
        exact hEven
      omega
    obtain ⟨k, hk⟩ := h3c
    exact ⟨k - (2 ^ a * x₀ - 1) / 3, by omega⟩
  refine ⟨(2 ^ a * x₀ - 1) / 3, hlt, hodd, ?_⟩
  intro n
  constructor
  · rintro ⟨hdiv, hoddq, htail⟩
    have hmx : 2 ^ a * ((3 * n + 1) / 2 ^ a) = 3 * n + 1 := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel hdiv
    have hxM' : (3 * n + 1) / 2 ^ a ≡ c' [MOD 2 ^ (w.sum + 1)] := (hc' _).mp htail
    have hxM'₀ : (3 * n + 1) / 2 ^ a ≡ x₀ [MOD 2 ^ (w.sum + 1)] :=
      hxM'.trans hx₀M'.symm
    have hx1 : 2 ^ a * ((3 * n + 1) / 2 ^ a) ≡ 1 [MOD 3] := by
      rw [hmx, Nat.ModEq]
      omega
    have hx3 : (3 * n + 1) / 2 ^ a ≡ x₀ [MOD 3] :=
      modEq_of_mul_left_cancel (coprime_two_pow_three a) (hx1.trans hmx₀.symm)
    have hxM3 : (3 * n + 1) / 2 ^ a ≡ x₀ [MOD 2 ^ (w.sum + 1) * 3] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hM'cop).mp ⟨hxM'₀, hx3⟩
    have hxge : x₀ ≤ (3 * n + 1) / 2 ^ a := by
      by_contra hlt'
      have hltq : (3 * n + 1) / 2 ^ a < x₀ := Nat.not_le.mp hlt'
      have hle : (3 * n + 1) / 2 ^ a ≤ x₀ := Nat.le_of_lt hltq
      have hpos : 0 < x₀ - (3 * n + 1) / 2 ^ a := Nat.sub_pos_of_lt hltq
      have hdvd : 2 ^ (w.sum + 1) * 3 ∣ x₀ - (3 * n + 1) / 2 ^ a :=
        (Nat.modEq_iff_dvd' hle).mp hxM3
      have hsmall : x₀ - (3 * n + 1) / 2 ^ a < 2 ^ (w.sum + 1) * 3 :=
        lt_of_le_of_lt (Nat.sub_le _ _) hx₀lt
      exact Nat.not_dvd_of_pos_of_lt hpos hsmall hdvd
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add hxge).mp hxM3.symm
    -- 终点类由 `x` 的类经 `(2^a x - 1)/3` 得到。先把商写成 `x₀ + M'·3·k`，
    -- 再乘回 `2^a`，这一步只用「末端分子可除」；「每步商为奇数」在别处使用。
    have hq0 : 3 * n + 1 = 2 ^ a * (x₀ + 2 ^ (w.sum + 1) * 3 * k) := by
      calc 3 * n + 1 = 2 ^ a * ((3 * n + 1) / 2 ^ a) := hmx.symm
        _ = 2 ^ a * (x₀ + 2 ^ (w.sum + 1) * 3 * k) := by rw [hk]
    have hpow : 2 ^ (w.sum + 1 + a) = 2 ^ a * 2 ^ (w.sum + 1) := by
      rw [show w.sum + 1 + a = a + (w.sum + 1) by omega, pow_add]
    have hq : 3 * n + 1 = 2 ^ a * x₀ + 3 * (2 ^ (w.sum + 1 + a) * k) := by
      rw [hpow, hq0]
      ring
    have h3n : 3 * n = 3 * ((2 ^ a * x₀ - 1) / 3) +
        3 * (2 ^ (w.sum + 1 + a) * k) := by
      omega
    have hmod : 3 * n ≡ 3 * ((2 ^ a * x₀ - 1) / 3) [MOD 2 ^ (w.sum + 1 + a)] := by
      rw [Nat.ModEq, h3n]
      rw [show 3 * (2 ^ (w.sum + 1 + a) * k) =
        2 ^ (w.sum + 1 + a) * (3 * k) by ring]
      rw [Nat.add_mul_mod_self_left]
    exact modEq_of_mul_left_cancel
      (coprime_two_pow_three (w.sum + 1 + a)).symm hmod
  · intro hn
    -- 反向：先由剩余类得到 `n = c + M·t`，再恢复每一步的整除与奇数性。
    have hcmod : n % 2 ^ (w.sum + 1 + a) = (2 ^ a * x₀ - 1) / 3 := by
      have h := hn
      rw [Nat.ModEq] at h
      rwa [Nat.mod_eq_of_lt hlt] at h
    have hcle : (2 ^ a * x₀ - 1) / 3 ≤ n := by
      rw [← hcmod]
      exact Nat.mod_le n _
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add hcle).mp hn.symm
    have hpow : 2 ^ (w.sum + 1 + a) = 2 ^ a * 2 ^ (w.sum + 1) := by
      rw [show w.sum + 1 + a = a + (w.sum + 1) by omega, pow_add]
    have h3n : 3 * n + 1 = 2 ^ a * (x₀ + 3 * 2 ^ (w.sum + 1) * t) := by
      calc 3 * n + 1
          = 3 * ((2 ^ a * x₀ - 1) / 3) + 1 +
              3 * (2 ^ (w.sum + 1 + a) * t) := by
            rw [ht]
            ring
        _ = 2 ^ a * x₀ + 3 * (2 ^ (w.sum + 1 + a) * t) := by rw [hspec]
        _ = 2 ^ a * (x₀ + 3 * 2 ^ (w.sum + 1) * t) := by
            rw [hpow]
            ring
    have hquot : (3 * n + 1) / 2 ^ a = x₀ + 3 * 2 ^ (w.sum + 1) * t := by
      rw [h3n]
      exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)
    have hqodd : Odd (x₀ + 3 * 2 ^ (w.sum + 1) * t) := by
      have heven : Even (3 * 2 ^ (w.sum + 1) * t) := by
        rw [even_iff_two_dvd]
        have h2 : 2 ∣ 2 ^ (w.sum + 1) := by
          have h := pow_dvd_pow 2 (show 1 ≤ w.sum + 1 by omega)
          simpa using h
        exact h2.trans ⟨3 * t, by ring⟩
      exact hx₀odd.add_even heven
    have hqM' : x₀ + 3 * 2 ^ (w.sum + 1) * t ≡ c' [MOD 2 ^ (w.sum + 1)] := by
      have hx' : x₀ + 3 * 2 ^ (w.sum + 1) * t ≡ x₀ [MOD 2 ^ (w.sum + 1)] := by
        rw [Nat.ModEq]
        rw [show x₀ + 3 * 2 ^ (w.sum + 1) * t =
          x₀ + 2 ^ (w.sum + 1) * (3 * t) by ring]
        rw [Nat.add_mul_mod_self_left]
      exact hx'.trans hx₀M'
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨_, h3n⟩
    · rw [hquot]
      exact hqodd
    · rw [hquot]
      exact (hc' _).mpr hqM'

/-- 每个非空正指数词恰由模 `2^{S_r + 1}` 的一个奇剩余类实现。

「恰」包含三层：类代表落在 `[0, 2^{S_r+1})`、代表为奇数、实现集合与同余类完全重合。
每一步除完后必须为奇数，这一条在 `realizes_cons_class` 的 CRT 构造里使用；
只验证末端分子被 `2^{S_r}` 整除会混入另一条分支。 -/
theorem realizes_class {w : List ℕ} (hne : w ≠ [])
    (hpos : ∀ a ∈ w, 0 < a) :
    ∃ c : ℕ, c < 2 ^ (w.sum + 1) ∧ Odd c ∧
      ∀ n, Realizes w n ↔ n ≡ c [MOD 2 ^ (w.sum + 1)] := by
  revert hne hpos
  induction w with
  | nil =>
      intro hne _
      exact absurd rfl hne
  | cons a w ih =>
      intro hne hpos
      cases w with
      | nil =>
          obtain ⟨hlt, hodd, hclass⟩ := singleStep_class a (hpos a (by simp))
          refine ⟨stepClass a, hlt, hodd, ?_⟩
          intro n
          rw [realizes_cons]
          simpa [realizes_nil] using hclass n
      | cons b w =>
          have hwne : b :: w ≠ [] := by simp
          have hpos' : ∀ x ∈ b :: w, 0 < x := fun x hx => hpos x (by simp [hx])
          obtain ⟨c', hc'lt, hc'odd, hc'⟩ := ih hwne hpos'
          obtain ⟨c, hclt, hcodd, hc⟩ :=
            realizes_cons_class a (hpos a (by simp)) (b :: w) c' hc'lt hc'odd hc'
          have hsum : (a :: b :: w).sum + 1 = (b :: w).sum + 1 + a := by
            simp [List.sum_cons]
            omega
          refine ⟨c, ?_, hcodd, ?_⟩
          · rwa [hsum]
          · intro n
            rw [hsum]
            exact hc n

/-- 从奇数出发时，实现词中的每个指数都严格为正。

奇数 `n` 使 `3n + 1` 为偶数，故第一次除 2 至少除一次；除完后的商仍为奇数，
归纳即得。这条引理把「实现」与「正指数词」接上，供唯一性使用。 -/
theorem realizes_pos_of_odd :
    ∀ (w : List ℕ) (n : ℕ), Odd n → Realizes w n → ∀ a ∈ w, 0 < a
  | [], n, hn, h => by
      intro a ha
      exact absurd ha (by simp)
  | a :: w, n, hn, h => by
      intro b hb
      obtain ⟨-, hodd, htail⟩ := (realizes_cons a w n).mp h
      have ha : 0 < a := by
        by_contra h0
        have hzero : a = 0 := Nat.eq_zero_of_not_pos h0
        have hodd' : Odd (3 * n + 1) := by simpa [hzero] using hodd
        have heven : Even (3 * n + 1) := by
          obtain ⟨k, hk⟩ := hn
          exact ⟨3 * k + 2, by omega⟩
        exact Nat.not_odd_iff_even.mpr heven hodd'
      rcases List.mem_cons.mp hb with rfl | hbw
      · exact ha
      · exact realizes_pos_of_odd w ((3 * n + 1) / 2 ^ a) hodd htail b hbw

end FormalDerivativeCollatz
