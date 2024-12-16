import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

set_option linter.style.haveILetI false

/-!
# 五次幂条件下的七次幂分解：本原解排除

设 `x, y, z, t` 为正整数，`x, y, z` 两两互素，满足
`x^5 + y^7 = z^11`，且 `z = t^5`。令

`U = t^11`, `V = x`, `H = U^4 + U^3 V + U^2 V^2 + U V^3 + V^4`。

则 `(U - V)·H = y^7`，且 `U > V ≥ 1`、`gcd(U, V) = 1`。此外

`H ≡ (U - V)^4 (mod 5)`，`H ≡ 5 V^4 (mod 25)`（在 `5 ∣ U - V` 时），

所以 `gcd(U - V, H)` 只能来自 `5`。

本文件证明：必然存在素数 `p ∣ y` 满足 `p ≡ 1 (mod 5)`。换言之，若 `y`
的所有素因子都不在模 `5` 的 `1` 类中，则 `z` 不可能是五次幂。对每个
`p ≠ 5`、`p ∣ H` 的素数，文件还给出精确赋值式

`v_p(H) = 7·v_p(y)`。

信息来自与 Wronskian 成本预算无关的独立算术结构：`H` 是五次圆分多项式的
齐次值，`p ∣ H` 迫使 `U/V` 在 `F_p^×` 中的阶恰为 `5`，于是 `5 ∣ p - 1`。

进一步，若 `5 ∣ y`，则完整分解为

`U - V = 5^6 a^7`，`H = 5 b^7`，`y = 5ab`，`5 ∤ b`。

在 `F_43` 中枚举第七幂值，可把该分支归约到三个剩余类
`U = V`、`U = 2V`、`V = 2U (mod 43)`，再由 `gcd(U, V) = 1` 推出
`43 ∤ x·z`。

属三曲线层：恒等式 `4H = 5(U^2 + V^2)^2 - (U - V)^4` 把分解数据送到曲线

`A = b/(125 a^4)`，`B = 5(U^2 + V^2)/(U - V)^2`，`5B^2 = 4A^7 + 25`，

并附带平方条件 `2B - 5 = 5C^2`（`C = (U + V)/(U - V)`）与重构公式
`U = 5^6 a^7 (C+1)/2`、`V = 5^6 a^7 (C-1)/2`。文件证明提升判据：曲线点连同
`A` 的分解形式与平方条件，重构出的整数 `U, V` 自动满足 `Φ_5(U, V) = 5b^7`，
所以"能否提升"的唯一剩余障碍是 `U = t^11` 必须是 `11` 次幂（外加 `gcd(U,V)=1`
与正性）。同一层还排除一整类有理点：`A` 不能是 `5`-adic 整数，因为
`A = b/(125 a^4)`、`5 ∤ b` 迫使 `v_5(A) ≤ -3`。

全局出口：把 `U = t^11`、`V = U - 5^6 a^7` 代入 `Φ_5` 得到**分支方程**

`b^7 = t^44 - 2·5^6 a^7 t^33 + 2·5^12 a^14 t^22 - 5^18 a^21 t^11 + 5^23 a^28`，

并证明其逆：任意满足该方程（且 `x = t^11 - 5^6 a^7 ≥ 0`）的 `(a, b, t)` 自动给出
原方程的解 `x^5 + (5ab)^7 = (t^5)^11`。因此该分支的可解性等价于这一个显式方程；
曲线点、模 `43` 与 `5`-adic 结论都是它的推论。另有一个新的整数结论：
`5 ∣ y` 分支上恒有 `b ≡ 1 (mod 5)`（由 `Φ_5(U,V) = 5V^4 + (U-V)(...)` 得
`b^7 ≡ V^4 ≡ 1`，再用 `F_5^×` 中七次幂是双射）。
-/

namespace FormalDerivative

/-- 五次圆分多项式的齐次形式 `U^4 + U^3 V + U^2 V^2 + U V^3 + V^4`。 -/
def fifthCyclotomic (U V : ℕ) : ℕ :=
  U ^ 4 + U ^ 3 * V + U ^ 2 * V ^ 2 + U * V ^ 3 + V ^ 4

/-- `V > 0` 时五次圆分齐次值严格为正。 -/
lemma fifthCyclotomic_pos {U V : ℕ} (hV : 0 < V) : 0 < fifthCyclotomic U V := by
  unfold fifthCyclotomic
  have h : 0 < V ^ 4 := pow_pos hV 4
  omega

/-- 五次圆分齐次值减去 `5 V^4` 后是 `U - V` 的倍数。 -/
lemma fifthCyclotomic_eq_sub_mul {U V : ℕ} (hUV : V ≤ U) :
    fifthCyclotomic U V =
      5 * V ^ 4 +
        (U - V) * (U ^ 3 + 2 * U ^ 2 * V + 3 * U * V ^ 2 + 4 * V ^ 3) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hUV
  rw [Nat.add_sub_cancel_left]
  unfold fifthCyclotomic
  ring

/-- 五次幂差分解：`(U - V)·Φ_5(U, V) = U^5 - V^5`。 -/
lemma sub_mul_fifthCyclotomic {U V : ℕ} (hUV : V ≤ U) :
    (U - V) * fifthCyclotomic U V = U ^ 5 - V ^ 5 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hUV
  rw [Nat.add_sub_cancel_left]
  have key : d * fifthCyclotomic (V + d) V + V ^ 5 = (V + d) ^ 5 := by
    unfold fifthCyclotomic
    ring
  omega

/-- 模 `5`：`H ≡ (U - V)^4`。 -/
lemma fifthCyclotomic_cast_five {U V : ℕ} (hUV : V ≤ U) :
    ((fifthCyclotomic U V : ℕ) : ZMod 5) = ((U - V : ℕ) : ZMod 5) ^ 4 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hUV
  rw [Nat.add_sub_cancel_left]
  unfold fifthCyclotomic
  push_cast
  ring_nf
  rw [show (5 : ZMod 5) = 0 by decide, show (10 : ZMod 5) = 0 by decide]
  ring

/-- 模 `25`：当 `5 ∣ U - V` 时，`H ≡ 5 V^4`。 -/
lemma fifthCyclotomic_cast_twentyfive {U V : ℕ} (hUV : V ≤ U) (h5sub : 5 ∣ U - V) :
    ((fifthCyclotomic U V : ℕ) : ZMod 25) = 5 * ((V : ℕ) : ZMod 25) ^ 4 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hUV
  have h5d : 5 ∣ d := by
    simpa [Nat.add_sub_cancel_left] using h5sub
  obtain ⟨k, hk⟩ := h5d
  rw [hk]
  unfold fifthCyclotomic
  push_cast
  ring_nf
  rw [show (625 : ZMod 25) = 0 by decide, show (250 : ZMod 25) = 0 by decide,
    show (50 : ZMod 25) = 0 by decide]
  ring

/-- 若 `5 ∣ H`，则 `5 ∣ U - V`。 -/
lemma five_dvd_sub_of_five_dvd_fifthCyclotomic {U V : ℕ} (hUV : V ≤ U)
    (h : 5 ∣ fifthCyclotomic U V) : 5 ∣ U - V := by
  have h0 : ((fifthCyclotomic U V : ℕ) : ZMod 5) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 5).mpr h
  rw [fifthCyclotomic_cast_five hUV] at h0
  have h4 : 5 ∣ (U - V) ^ 4 := by
    rw [← ZMod.natCast_eq_zero_iff ((U - V) ^ 4) 5]
    push_cast
    exact h0
  exact (show Nat.Prime 5 by norm_num).dvd_of_dvd_pow h4

/-- 互素且 `5 ∣ U - V` 时，`5 ∤ V`。 -/
lemma not_five_dvd_right_of_coprime {U V : ℕ} (hUV : V ≤ U) (hcop : U.Coprime V)
    (h5sub : 5 ∣ U - V) : ¬ 5 ∣ V := by
  intro h5V
  have h5U : 5 ∣ U := by
    have h := Nat.dvd_add h5sub h5V
    rwa [Nat.sub_add_cancel hUV] at h
  have h5g : 5 ∣ U.gcd V := Nat.dvd_gcd h5U h5V
  rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at h5g
  exact absurd h5g (by norm_num)

/-- 在 `5 ∣ U - V` 且 `5 ∤ V` 时，`25 ∤ H`。 -/
lemma not_twentyfive_dvd_of_five_dvd_fifthCyclotomic {U V : ℕ} (hUV : V ≤ U)
    (h5sub : 5 ∣ U - V) (h5V : ¬ 5 ∣ V) :
    ¬ 25 ∣ fifthCyclotomic U V := by
  intro h25
  have h0 : ((fifthCyclotomic U V : ℕ) : ZMod 25) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 25).mpr h25
  rw [fifthCyclotomic_cast_twentyfive hUV h5sub] at h0
  have h5v4 : 25 ∣ 5 * V ^ 4 := by
    rw [← ZMod.natCast_eq_zero_iff (5 * V ^ 4) 25]
    push_cast
    exact h0
  have h5V4 : 5 ∣ V ^ 4 := by
    have h : 5 * 5 ∣ 5 * V ^ 4 := by simpa using h5v4
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 5) h
  exact h5V ((show Nat.Prime 5 by norm_num).dvd_of_dvd_pow h5V4)

/-- `H > 5`（在 `0 < V < U` 时）。 -/
lemma five_lt_fifthCyclotomic {U V : ℕ} (hV : 0 < V) (hUV : V < U) :
    5 < fifthCyclotomic U V := by
  have hU2 : 2 ≤ U := by omega
  have hpow : 16 ≤ U ^ 4 := by
    have h := Nat.pow_le_pow_left hU2 4
    norm_num at h
    exact h
  have hle : U ^ 4 ≤ fifthCyclotomic U V := by
    unfold fifthCyclotomic
    omega
  omega

/-- `H` 必有一个不等于 `5` 的素因子。 -/
lemma exists_prime_dvd_fifthCyclotomic_ne_five {U V : ℕ} (hV : 0 < V) (hUV : V < U)
    (hcop : U.Coprime V) :
    ∃ p, p.Prime ∧ p ≠ 5 ∧ p ∣ fifthCyclotomic U V := by
  have hHgt : 5 < fifthCyclotomic U V := five_lt_fifthCyclotomic hV hUV
  by_cases h5H : 5 ∣ fifthCyclotomic U V
  · have h5sub : 5 ∣ U - V := five_dvd_sub_of_five_dvd_fifthCyclotomic hUV.le h5H
    have h5V : ¬ 5 ∣ V := not_five_dvd_right_of_coprime hUV.le hcop h5sub
    have h25 : ¬ 25 ∣ fifthCyclotomic U V :=
      not_twentyfive_dvd_of_five_dvd_fifthCyclotomic hUV.le h5sub h5V
    have hdiv5 : fifthCyclotomic U V = 5 * (fifthCyclotomic U V / 5) :=
      (Nat.mul_div_cancel' h5H).symm
    have hgt1 : 1 < fifthCyclotomic U V / 5 := by omega
    obtain ⟨p, hp, hpdvd⟩ :=
      Nat.exists_prime_and_dvd (n := fifthCyclotomic U V / 5) (by omega)
    have hpH : p ∣ fifthCyclotomic U V :=
      dvd_trans hpdvd (Nat.div_dvd_of_dvd h5H)
    refine ⟨p, hp, ?_, hpH⟩
    intro hpeq
    have h5d : 5 ∣ fifthCyclotomic U V / 5 := hpeq ▸ hpdvd
    have h25dvd : 25 ∣ fifthCyclotomic U V := by
      rw [hdiv5]
      simpa using mul_dvd_mul_left 5 h5d
    exact h25 h25dvd
  · obtain ⟨p, hp, hpdvd⟩ :=
      Nat.exists_prime_and_dvd (n := fifthCyclotomic U V) (by omega)
    exact ⟨p, hp, fun hpeq => h5H (hpeq ▸ hpdvd), hpdvd⟩

/-- `p ∣ H` 推出 `p ∣ y`（由 `(U - V)·H = y^7`）。 -/
lemma prime_dvd_y_of_dvd_fifthCyclotomic {U V y : ℕ}
    (hfac : (U - V) * fifthCyclotomic U V = y ^ 7)
    {p : ℕ} (hp : p.Prime) (hpH : p ∣ fifthCyclotomic U V) : p ∣ y := by
  have hdiv : p ∣ y ^ 7 := by
    rw [← hfac]
    exact dvd_mul_of_dvd_right hpH (U - V)
  exact hp.dvd_of_dvd_pow hdiv

/-- 互素时，整除 `H` 的素数不可能整除 `V`。 -/
lemma not_dvd_right_of_prime_dvd_fifthCyclotomic {U V : ℕ} (hcop : U.Coprime V)
    {p : ℕ} (hp : p.Prime) (hpH : p ∣ fifthCyclotomic U V) : ¬ p ∣ V := by
  intro hpV
  have hsplit : fifthCyclotomic U V =
      U ^ 4 + V * (U ^ 3 + U ^ 2 * V + U * V ^ 2 + V ^ 3) := by
    unfold fifthCyclotomic
    ring
  have h1 : p ∣ U ^ 4 + V * (U ^ 3 + U ^ 2 * V + U * V ^ 2 + V ^ 3) := by
    rw [← hsplit]
    exact hpH
  have h2 : p ∣ U ^ 4 :=
    (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpV
      (U ^ 3 + U ^ 2 * V + U * V ^ 2 + V ^ 3))).mpr h1
  have hpU : p ∣ U := hp.dvd_of_dvd_pow h2
  have hg : p ∣ U.gcd V := Nat.dvd_gcd hpU hpV
  rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hg
  exact hp.not_dvd_one hg

/-- 互素时，整除 `H` 的素数不可能整除 `U`。 -/
lemma not_dvd_left_of_prime_dvd_fifthCyclotomic {U V : ℕ} (hcop : U.Coprime V)
    {p : ℕ} (hp : p.Prime) (hpH : p ∣ fifthCyclotomic U V) : ¬ p ∣ U := by
  intro hpU
  have hsplit : fifthCyclotomic U V =
      V ^ 4 + U * (U ^ 3 + U ^ 2 * V + U * V ^ 2 + V ^ 3) := by
    unfold fifthCyclotomic
    ring
  have h1 : p ∣ V ^ 4 + U * (U ^ 3 + U ^ 2 * V + U * V ^ 2 + V ^ 3) := by
    rw [← hsplit]
    exact hpH
  have h2 : p ∣ V ^ 4 :=
    (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpU
      (U ^ 3 + U ^ 2 * V + U * V ^ 2 + V ^ 3))).mpr h1
  have hpV : p ∣ V := hp.dvd_of_dvd_pow h2
  have hg : p ∣ U.gcd V := Nat.dvd_gcd hpU hpV
  rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hg
  exact hp.not_dvd_one hg

/-- `p ≠ 5` 且 `p ∣ H` 时，`p ∤ U - V`。 -/
lemma not_dvd_sub_of_prime_dvd_fifthCyclotomic {U V : ℕ} (hUV : V ≤ U)
    (hcop : U.Coprime V) {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hpH : p ∣ fifthCyclotomic U V) : ¬ p ∣ U - V := by
  intro hpS
  have hK : p ∣ (U - V) *
      (U ^ 3 + 2 * U ^ 2 * V + 3 * U * V ^ 2 + 4 * V ^ 3) :=
    dvd_mul_of_dvd_left hpS _
  have hsplit := fifthCyclotomic_eq_sub_mul hUV
  have h1 : p ∣ 5 * V ^ 4 +
      (U - V) * (U ^ 3 + 2 * U ^ 2 * V + 3 * U * V ^ 2 + 4 * V ^ 3) := by
    rw [← hsplit]
    exact hpH
  have h5v4 : p ∣ 5 * V ^ 4 := (Nat.dvd_add_iff_left hK).mpr h1
  have hpV : ¬ p ∣ V := not_dvd_right_of_prime_dvd_fifthCyclotomic hcop hp hpH
  have hpV4 : ¬ p ∣ V ^ 4 := fun h => hpV (hp.dvd_of_dvd_pow h)
  rcases (hp.dvd_mul).mp h5v4 with h5 | hV4
  · have : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5
    exact hp5 this
  · exact hpV4 hV4

/-- 主阶数结论：整除 `H` 的素数 `p ≠ 5` 满足 `p ≡ 1 (mod 5)`。 -/
lemma mod_five_eq_one_of_prime_dvd_fifthCyclotomic {U V : ℕ} (hUV : V < U)
    (hcop : U.Coprime V) {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hpH : p ∣ fifthCyclotomic U V) : p % 5 = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpU : ¬ p ∣ U := not_dvd_left_of_prime_dvd_fifthCyclotomic hcop hp hpH
  have hpV : ¬ p ∣ V := not_dvd_right_of_prime_dvd_fifthCyclotomic hcop hp hpH
  have hpS : ¬ p ∣ U - V :=
    not_dvd_sub_of_prime_dvd_fifthCyclotomic hUV.le hcop hp hp5 hpH
  let u : ZMod p := (U : ZMod p)
  let v : ZMod p := (V : ZMod p)
  have hu : u ≠ 0 := by
    intro h
    exact hpU ((ZMod.natCast_eq_zero_iff U p).mp (by simpa [u] using h))
  have hv : v ≠ 0 := by
    intro h
    exact hpV ((ZMod.natCast_eq_zero_iff V p).mp (by simpa [v] using h))
  have hpoly : u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4 = 0 := by
    have h0 : ((fifthCyclotomic U V : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hpH
    simpa [fifthCyclotomic, u, v] using h0
  let ω : ZMod p := u * v⁻¹
  have hω0 : ω ≠ 0 := by
    simpa [ω] using mul_ne_zero hu (inv_ne_zero hv)
  have hωpoly : ω ^ 4 + ω ^ 3 + ω ^ 2 + ω + 1 = 0 := by
    have hfactor : v ^ 4 * (ω ^ 4 + ω ^ 3 + ω ^ 2 + ω + 1) =
        u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4 := by
      simp only [ω]
      field_simp
    have hv4 : v ^ 4 ≠ 0 := pow_ne_zero 4 hv
    have hzero : v ^ 4 * (ω ^ 4 + ω ^ 3 + ω ^ 2 + ω + 1) = 0 :=
      hfactor.trans hpoly
    exact (mul_eq_zero.mp hzero).resolve_left hv4
  have hωne : ω ≠ 1 := by
    intro h
    have huv : u = v := by
      have h' := congrArg (fun z => z * v) h
      simpa [ω, mul_assoc, inv_mul_cancel₀ hv] using h'
    have hcast : ((U - V : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hUV.le]
      simpa [u, v] using sub_eq_zero.mpr huv
    exact hpS ((ZMod.natCast_eq_zero_iff (U - V) p).mp hcast)
  have hω5 : ω ^ 5 = 1 := by
    have key : ω ^ 5 - 1 = (ω - 1) * (ω ^ 4 + ω ^ 3 + ω ^ 2 + ω + 1) := by
      ring
    have hzero : ω ^ 5 - 1 = 0 := by rw [key, hωpoly, mul_zero]
    exact sub_eq_zero.mp hzero
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have horder : orderOf ω = 5 := orderOf_eq_prime hω5 hωne
  have hdvd : 5 ∣ p - 1 := by
    have h := ZMod.orderOf_dvd_card_sub_one hω0
    rwa [horder] at h
  obtain ⟨k, hk⟩ := hdvd
  have hp1le : 1 ≤ p := le_trans (by norm_num) hp.two_le
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp1le).symm
  rw [hp1, hk, Nat.add_comm, Nat.add_mul_mod_self_left]

/-- 精确赋值式：对 `p ≠ 5`、`p ∣ H` 的素数，`v_p(H) = 7·v_p(y)`。 -/
lemma factorization_fifthCyclotomic_eq_seven_mul {U V y : ℕ} (hV : 0 < V)
    (hUV : V < U) (hcop : U.Coprime V)
    (hfac : (U - V) * fifthCyclotomic U V = y ^ 7)
    {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (hpH : p ∣ fifthCyclotomic U V) :
    (fifthCyclotomic U V).factorization p = 7 * y.factorization p := by
  have hHne : fifthCyclotomic U V ≠ 0 := Nat.ne_of_gt (fifthCyclotomic_pos hV)
  have hSne : U - V ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hUV)
  have hpS : ¬ p ∣ U - V :=
    not_dvd_sub_of_prime_dvd_fifthCyclotomic hUV.le hcop hp hp5 hpH
  have hzero : (U - V).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpS
  have hmul : ((U - V) * fifthCyclotomic U V).factorization p =
      (U - V).factorization p + (fifthCyclotomic U V).factorization p := by
    rw [Nat.factorization_mul hSne hHne, Finsupp.add_apply]
  have hpow : (y ^ 7).factorization p = 7 * y.factorization p := by
    rw [Nat.factorization_pow]
    simp
  calc (fifthCyclotomic U V).factorization p
      = (U - V).factorization p + (fifthCyclotomic U V).factorization p := by
        rw [hzero, zero_add]
    _ = ((U - V) * fifthCyclotomic U V).factorization p := hmul.symm
    _ = (y ^ 7).factorization p := by rw [hfac]
    _ = 7 * y.factorization p := hpow

/-- 五次幂条件下七次幂分解的基本数据：`x < t^11`、`t^11` 与 `x` 互素，
且 `(t^11 - x)·Φ_5(t^11, x) = y^7`。 -/
lemma fifth_power_data {x y z t : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxz : x.Coprime z) (heq : x ^ 5 + y ^ 7 = z ^ 11) (hz : z = t ^ 5) :
    x < t ^ 11 ∧ (t ^ 11).Coprime x ∧
      (t ^ 11 - x) * fifthCyclotomic (t ^ 11) x = y ^ 7 := by
  have hzpos : 0 < z := by
    by_contra h
    have hz0 : z = 0 := by omega
    have hx5 : 0 < x ^ 5 := pow_pos hx 5
    have hy7 : 0 < y ^ 7 := pow_pos hy 7
    rw [hz0] at heq
    simp only [zero_pow (by norm_num : 11 ≠ 0)] at heq
    omega
  have htz : t ∣ z := ⟨t ^ 4, by rw [hz]; ring⟩
  have htx : t.Coprime x := (hxz.coprime_dvd_right htz).symm
  have hcop : (t ^ 11).Coprime x :=
    (Nat.coprime_pow_left_iff (by norm_num : 0 < 11) t x).mpr htx
  have hU5 : (t ^ 11) ^ 5 = x ^ 5 + y ^ 7 := by
    rw [heq, hz]
    ring_nf
  have hsub : (t ^ 11) ^ 5 - x ^ 5 = y ^ 7 := by
    rw [hU5, Nat.add_sub_cancel_left]
  have hxU : x < t ^ 11 := by
    have hlt : x ^ 5 < (t ^ 11) ^ 5 := by
      rw [hU5]
      exact Nat.lt_add_of_pos_right (pow_pos hy 7)
    exact (Nat.pow_lt_pow_iff_left (by norm_num : (5 : ℕ) ≠ 0)).mp hlt
  have hfac : (t ^ 11 - x) * fifthCyclotomic (t ^ 11) x = y ^ 7 := by
    rw [sub_mul_fifthCyclotomic hxU.le]
    exact hsub
  exact ⟨hxU, hcop, hfac⟩

/-- **本原解排除主定理**：若 `x, y, z` 两两互素、`x^5 + y^7 = z^11` 且
`z` 是完全五次幂，则存在素数 `p ∣ y` 满足 `p ≡ 1 (mod 5)`。 -/
theorem exists_prime_dvd_y_of_fifth_power {x y z t : ℕ} (hx : 0 < x) (hy : 0 < y)
    (_hxy : x.Coprime y) (hxz : x.Coprime z) (_hyz : y.Coprime z)
    (heq : x ^ 5 + y ^ 7 = z ^ 11) (hz : z = t ^ 5) :
    ∃ p, p.Prime ∧ p ∣ y ∧ p % 5 = 1 := by
  obtain ⟨hxU, hcop, hfac⟩ := fifth_power_data hx hy hxz heq hz
  obtain ⟨p, hp, hp5, hpH⟩ :=
    exists_prime_dvd_fifthCyclotomic_ne_five hx hxU hcop
  exact ⟨p, hp, prime_dvd_y_of_dvd_fifthCyclotomic hfac hp hpH,
    mod_five_eq_one_of_prime_dvd_fifthCyclotomic hxU hcop hp hp5 hpH⟩

/-- 原方程形式的精确赋值式：若 `p ≠ 5` 是整除
`Φ_5(t^11, x)` 的素数，则 `p ∣ y`、`p ≡ 1 (mod 5)`，且
`v_p(Φ_5(t^11, x)) = 7·v_p(y)`。 -/
theorem factorization_fifthCyclotomic_of_fifth_power {x y z t : ℕ} (hx : 0 < x)
    (hy : 0 < y) (_hxy : x.Coprime y) (hxz : x.Coprime z) (_hyz : y.Coprime z)
    (heq : x ^ 5 + y ^ 7 = z ^ 11) (hz : z = t ^ 5)
    {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (hpH : p ∣ fifthCyclotomic (t ^ 11) x) :
    p ∣ y ∧ p % 5 = 1 ∧
      (fifthCyclotomic (t ^ 11) x).factorization p = 7 * y.factorization p := by
  obtain ⟨hxU, hcop, hfac⟩ := fifth_power_data hx hy hxz heq hz
  exact ⟨prime_dvd_y_of_dvd_fifthCyclotomic hfac hp hpH,
    mod_five_eq_one_of_prime_dvd_fifthCyclotomic hxU hcop hp hp5 hpH,
    factorization_fifthCyclotomic_eq_seven_mul hx hxU hcop hfac hp hp5 hpH⟩

/-- 逆否形式：若 `y` 的每个素因子都不满足 `p ≡ 1 (mod 5)`，则 `z` 不是五次幂。 -/
theorem not_fifth_power_of_no_prime_one_mod_five {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (heq : x ^ 5 + y ^ 7 = z ^ 11)
    (hno : ∀ p, p.Prime → p ∣ y → p % 5 ≠ 1) :
    ¬ ∃ t, z = t ^ 5 := by
  rintro ⟨t, rfl⟩
  obtain ⟨p, hp, hpy, hpmod⟩ :=
    exists_prime_dvd_y_of_fifth_power hx hy hxy hxz hyz heq rfl
  exact hno p hp hpy hpmod

/-- `gcd(U - V, Φ_5(U, V))` 只能来自 `5`。 -/
lemma gcd_sub_fifthCyclotomic_dvd_five {U V : ℕ} (hUV : V ≤ U) (hcop : U.Coprime V) :
    (U - V).gcd (fifthCyclotomic U V) ∣ 5 := by
  set S := U - V with hSdef
  set H := fifthCyclotomic U V with hHdef
  set g := S.gcd H with hgdef
  have hgS : g ∣ S := Nat.gcd_dvd_left _ _
  have hgH : g ∣ H := Nat.gcd_dvd_right _ _
  have hsplit : H = 5 * V ^ 4 +
      S * (U ^ 3 + 2 * U ^ 2 * V + 3 * U * V ^ 2 + 4 * V ^ 3) := by
    rw [hHdef, hSdef]
    exact fifthCyclotomic_eq_sub_mul hUV
  have hK : g ∣ S * (U ^ 3 + 2 * U ^ 2 * V + 3 * U * V ^ 2 + 4 * V ^ 3) :=
    dvd_mul_of_dvd_left hgS _
  have h1 : g ∣ 5 * V ^ 4 +
      S * (U ^ 3 + 2 * U ^ 2 * V + 3 * U * V ^ 2 + 4 * V ^ 3) := by
    rw [← hsplit]
    exact hgH
  have hg5v4 : g ∣ 5 * V ^ 4 := (Nat.dvd_add_iff_left hK).mpr h1
  have hgV : g.Coprime V := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdU : g.gcd V ∣ U := by
      have h1 : g.gcd V ∣ S := dvd_trans (Nat.gcd_dvd_left g V) hgS
      have h2 : g.gcd V ∣ V := Nat.gcd_dvd_right g V
      have h3 : g.gcd V ∣ S + V := Nat.dvd_add h1 h2
      rwa [Nat.sub_add_cancel hUV] at h3
    have hd1 : g.gcd V ∣ 1 := by
      have h := Nat.dvd_gcd hdU (Nat.gcd_dvd_right g V)
      rwa [Nat.coprime_iff_gcd_eq_one.mp hcop] at h
    exact Nat.dvd_one.mp hd1
  exact (hgV.pow_right 4).dvd_of_dvd_mul_right hg5v4

/-- 算术核心：若 `S·H = y^7`、`gcd(S,H) ∣ 5`、`5 ∣ H`、`25 ∤ H`、`5 ∣ y`，
则 `S = 5^6 a^7`、`H = 5 b^7`、`y = 5ab`，且 `5 ∤ b`。 -/
lemma five_dvd_y_decomposition_core {S H y : ℕ} (hS : 0 < S) (hH : 0 < H)
    (hgcd : S.gcd H ∣ 5) (hfac : S * H = y ^ 7)
    (h5H : 5 ∣ H) (h25H : ¬ 25 ∣ H) (h5y : 5 ∣ y) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ¬ 5 ∣ b ∧
      S = 5 ^ 6 * a ^ 7 ∧ H = 5 * b ^ 7 ∧ y = 5 * a * b := by
  have hH5 : H = 5 * (H / 5) := (Nat.mul_div_cancel' h5H).symm
  have h5H' : ¬ 5 ∣ H / 5 := by
    intro h
    apply h25H
    rw [hH5]
    simpa using mul_dvd_mul_left 5 h
  have hy5 : y = 5 * (y / 5) := (Nat.mul_div_cancel' h5y).symm
  have h1 : 5 * (S * (H / 5)) = 5 ^ 7 * (y / 5) ^ 7 := by
    calc 5 * (S * (H / 5)) = S * (5 * (H / 5)) := by ring
      _ = S * H := by conv_rhs => rw [hH5]
      _ = y ^ 7 := hfac
      _ = (5 * (y / 5)) ^ 7 := by conv_lhs => rw [hy5]
      _ = 5 ^ 7 * (y / 5) ^ 7 := by ring
  have hcancel : S * (H / 5) = 5 ^ 6 * (y / 5) ^ 7 := by
    apply Nat.mul_left_cancel (by norm_num : 0 < 5)
    calc 5 * (S * (H / 5)) = 5 ^ 7 * (y / 5) ^ 7 := h1
      _ = 5 * (5 ^ 6 * (y / 5) ^ 7) := by ring
  have h5sixS : 5 ^ 6 ∣ S := by
    have hcop5 : Nat.Coprime (5 ^ 6) (H / 5) := by
      have h5cop : Nat.Coprime 5 (H / 5) :=
        (show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr h5H'
      exact h5cop.pow_left 6
    exact hcop5.dvd_of_dvd_mul_right ⟨(y / 5) ^ 7, hcancel⟩
  have hSdiv : S = 5 ^ 6 * (S / 5 ^ 6) := (Nat.mul_div_cancel' h5sixS).symm
  have hprod : (S / 5 ^ 6) * (H / 5) = (y / 5) ^ 7 := by
    have h0 : 5 ^ 6 * ((S / 5 ^ 6) * (H / 5)) = 5 ^ 6 * (y / 5) ^ 7 := by
      calc 5 ^ 6 * ((S / 5 ^ 6) * (H / 5)) = (5 ^ 6 * (S / 5 ^ 6)) * (H / 5) := by ring
        _ = S * (H / 5) := by rw [← hSdiv]
        _ = 5 ^ 6 * (y / 5) ^ 7 := hcancel
    exact Nat.mul_left_cancel (by norm_num : 0 < 5 ^ 6) h0
  have hgcd' : (S / 5 ^ 6).gcd (H / 5) = 1 := by
    have hdvd_g : (S / 5 ^ 6).gcd (H / 5) ∣ S.gcd H := by
      apply Nat.dvd_gcd
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.div_dvd_of_dvd h5sixS)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.div_dvd_of_dvd h5H)
    have hdvd5 : (S / 5 ^ 6).gcd (H / 5) ∣ 5 := dvd_trans hdvd_g hgcd
    have hnot5 : ¬ 5 ∣ (S / 5 ^ 6).gcd (H / 5) := fun h =>
      h5H' (dvd_trans h (Nat.gcd_dvd_right _ _))
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hdvd5 with h1 | h5
    · exact h1
    · exfalso
      rw [h5] at hnot5
      exact hnot5 (dvd_refl 5)
  have hunit : IsUnit ((S / 5 ^ 6).gcd (H / 5)) := by
    rw [hgcd']
    exact isUnit_one
  have hunit' : IsUnit ((H / 5).gcd (S / 5 ^ 6)) := by
    rw [Nat.gcd_comm (H / 5) (S / 5 ^ 6), hgcd']
    exact isUnit_one
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (α := ℕ) hunit hprod
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (α := ℕ) hunit'
    (by rw [mul_comm]; exact hprod)
  have hSdivpos : 0 < S / 5 ^ 6 := by
    rcases Nat.eq_zero_or_pos (S / 5 ^ 6) with h | h
    · rw [hSdiv, h, mul_zero] at hS
      exact absurd hS (lt_irrefl 0)
    · exact h
  have hHdivpos : 0 < H / 5 := by
    rcases Nat.eq_zero_or_pos (H / 5) with h | h
    · rw [hH5, h, mul_zero] at hH
      exact absurd hH (lt_irrefl 0)
    · exact h
  have ha_pos : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro ha0
    have : S / 5 ^ 6 = 0 := by rw [ha, ha0]; simp
    exact hSdivpos.ne' this
  have hb_pos : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hb0
    have : H / 5 = 0 := by rw [hb, hb0]; simp
    exact hHdivpos.ne' this
  have h5b : ¬ 5 ∣ b := by
    intro h
    apply h5H'
    rw [hb]
    exact dvd_pow h (by norm_num : 7 ≠ 0)
  refine ⟨a, b, ha_pos, hb_pos, h5b, ?_, ?_, ?_⟩
  · rw [hSdiv, ha]
  · rw [hH5, hb]
  · have h7 : y ^ 7 = (5 * a * b) ^ 7 := by
      rw [← hfac, hSdiv, hH5, ha, hb]
      ring
    exact Nat.pow_left_injective (by norm_num : 7 ≠ 0) h7

/-- 当 `5 ∣ y` 时，七次幂分解打包：`S = 5^6 a^7`、`H = 5 b^7`、`y = 5ab`、`5 ∤ b`。 -/
theorem five_dvd_y_decomposition {U V y : ℕ} (hV : 0 < V) (hUV : V < U)
    (hcop : U.Coprime V) (hfac : (U - V) * fifthCyclotomic U V = y ^ 7)
    (h5y : 5 ∣ y) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ¬ 5 ∣ b ∧
      U - V = 5 ^ 6 * a ^ 7 ∧ fifthCyclotomic U V = 5 * b ^ 7 ∧ y = 5 * a * b := by
  have hSpos : 0 < U - V := Nat.sub_pos_of_lt hUV
  have hHpos : 0 < fifthCyclotomic U V := fifthCyclotomic_pos hV
  have h5H : 5 ∣ fifthCyclotomic U V := by
    have h5prod : 5 ∣ (U - V) * fifthCyclotomic U V := by
      rw [hfac]
      exact dvd_pow h5y (by norm_num : 7 ≠ 0)
    rcases (show Nat.Prime 5 by norm_num).dvd_mul.mp h5prod with h5S | h5H
    · have hmod := fifthCyclotomic_cast_five hUV.le
      have hS0 : ((U - V : ℕ) : ZMod 5) = 0 :=
        (ZMod.natCast_eq_zero_iff _ 5).mpr h5S
      have h0 : ((fifthCyclotomic U V : ℕ) : ZMod 5) = 0 := by
        rw [hmod, hS0]
        ring
      exact (ZMod.natCast_eq_zero_iff _ 5).mp h0
    · exact h5H
  have h5S : 5 ∣ U - V := five_dvd_sub_of_five_dvd_fifthCyclotomic hUV.le h5H
  have h5V : ¬ 5 ∣ V := not_five_dvd_right_of_coprime hUV.le hcop h5S
  have h25H : ¬ 25 ∣ fifthCyclotomic U V :=
    not_twentyfive_dvd_of_five_dvd_fifthCyclotomic hUV.le h5S h5V
  have hgcd : (U - V).gcd (fifthCyclotomic U V) ∣ 5 :=
    gcd_sub_fifthCyclotomic_dvd_five hUV.le hcop
  exact five_dvd_y_decomposition_core hSpos hHpos hgcd hfac h5H h25H h5y

/-- 模 `43` 的第七幂测试：只有 `w = 1` 与 `w = -2` 通过。 -/
lemma zmod43_seventh_power_test :
    ∀ w : ZMod 43,
      (∃ z : ZMod 43, z ^ 7 = 25 * (5 * w ^ 4 + 10 * w ^ 3 + 10 * w ^ 2 + 5 * w + 1)) →
      w = 1 ∨ w = -2 := by
  decide

/-- 三个剩余类结论：在 `5 ∣ y` 的分支上，模 `43` 必有
`U = V`、`U = 2V` 或 `V = 2U`。 -/
theorem fortythree_residue_cases {U V y : ℕ} (hV : 0 < V) (hUV : V < U)
    (hcop : U.Coprime V) (hfac : (U - V) * fifthCyclotomic U V = y ^ 7)
    (h5y : 5 ∣ y) :
    (U : ZMod 43) = (V : ZMod 43) ∨
      (U : ZMod 43) = 2 * (V : ZMod 43) ∨
      (V : ZMod 43) = 2 * (U : ZMod 43) := by
  haveI : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  obtain ⟨a, b, ha, hb, h5b, hS, hH, hy⟩ :=
    five_dvd_y_decomposition hV hUV hcop hfac h5y
  have hu : (U : ZMod 43) = (V : ZMod 43) + ((U - V : ℕ) : ZMod 43) := by
    have hsubcast : ((U - V : ℕ) : ZMod 43) = (U : ZMod 43) - (V : ZMod 43) := by
      rw [Nat.cast_sub hUV.le]
    rw [hsubcast]
    ring
  by_cases h43S : 43 ∣ U - V
  · left
    have h0 : ((U - V : ℕ) : ZMod 43) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 43).mpr h43S
    rw [hu, h0, add_zero]
  · right
    have hs : ((U - V : ℕ) : ZMod 43) ≠ 0 := fun h =>
      h43S ((ZMod.natCast_eq_zero_iff (U - V) 43).mp h)
    have ha43 : ¬ 43 ∣ a := by
      intro h43a
      apply h43S
      rw [hS]
      exact dvd_mul_of_dvd_right (dvd_pow h43a (by norm_num : 7 ≠ 0)) _
    have ha0 : (a : ZMod 43) ≠ 0 := fun h =>
      ha43 ((ZMod.natCast_eq_zero_iff a 43).mp h)
    let w : ZMod 43 := (V : ZMod 43) * ((U - V : ℕ) : ZMod 43)⁻¹
    let z : ZMod 43 := (b : ZMod 43) * ((125 : ZMod 43) * (a : ZMod 43) ^ 4)⁻¹
    have hH_s : (fifthCyclotomic U V : ZMod 43) =
        ((U - V : ℕ) : ZMod 43) ^ 4 *
          (5 * w ^ 4 + 10 * w ^ 3 + 10 * w ^ 2 + 5 * w + 1) := by
      simp only [fifthCyclotomic, w]
      push_cast
      rw [hu]
      field_simp [hs]
      ring
    have hScast : ((U - V : ℕ) : ZMod 43) = 5 ^ 6 * (a : ZMod 43) ^ 7 := by
      rw [hS]
      push_cast
      ring
    have hHcast : (fifthCyclotomic U V : ZMod 43) = 5 * (b : ZMod 43) ^ 7 := by
      rw [hH]
      push_cast
      ring
    have hclear : z ^ 7 * (((U - V : ℕ) : ZMod 43) ^ 4) =
        25 * (fifthCyclotomic U V : ZMod 43) := by
      simp only [z]
      rw [hHcast, hScast]
      field_simp [ha0]
      rw [show (125 : ZMod 43) = 5 ^ 3 by norm_num]
      field_simp [show (5 : ZMod 43) ≠ 0 by
        intro h
        have := (ZMod.natCast_eq_zero_iff 5 43).mp h
        norm_num at this]
      ring
    have hz_eq : z ^ 7 = 25 * (fifthCyclotomic U V : ZMod 43) *
        (((U - V : ℕ) : ZMod 43) ^ 4)⁻¹ := by
      have hS4ne : (((U - V : ℕ) : ZMod 43) ^ 4) ≠ 0 := pow_ne_zero 4 hs
      have h := congrArg (fun w => w * (((U - V : ℕ) : ZMod 43) ^ 4)⁻¹) hclear
      rw [mul_assoc, mul_inv_cancel₀ hS4ne, mul_one] at h
      exact h
    have hz7 : z ^ 7 = 25 * (5 * w ^ 4 + 10 * w ^ 3 + 10 * w ^ 2 + 5 * w + 1) := by
      rw [hz_eq, hH_s]
      field_simp [hs]
    have hw : w = 1 ∨ w = -2 := zmod43_seventh_power_test w ⟨z, hz7⟩
    rcases hw with hw1 | hw2
    · left
      have hVs : (V : ZMod 43) = ((U - V : ℕ) : ZMod 43) := by
        have h := congrArg (fun t => t * ((U - V : ℕ) : ZMod 43)) hw1
        simpa [w, mul_assoc, inv_mul_cancel₀ hs] using h
      have hU : (U : ZMod 43) = 2 * ((U - V : ℕ) : ZMod 43) := by
        rw [hu, hVs]
        ring
      rw [hU, hVs]
    · right
      have hVs : (V : ZMod 43) = -2 * ((U - V : ℕ) : ZMod 43) := by
        have h := congrArg (fun t => t * ((U - V : ℕ) : ZMod 43)) hw2
        simpa [w, mul_assoc, inv_mul_cancel₀ hs] using h
      have hU : (U : ZMod 43) = -((U - V : ℕ) : ZMod 43) := by
        rw [hu, hVs]
        ring
      rw [hVs, hU]
      ring

/-- 三个剩余类结合互素性，排除 `43 ∣ U` 与 `43 ∣ V`。 -/
private lemma zmod43_not_dvd_of_cases {U V : ℕ} (hcop : U.Coprime V)
    (h : (U : ZMod 43) = (V : ZMod 43) ∨
      (U : ZMod 43) = 2 * (V : ZMod 43) ∨
      (V : ZMod 43) = 2 * (U : ZMod 43)) :
    ¬ 43 ∣ U ∧ ¬ 43 ∣ V := by
  haveI : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  have hzero : ∀ n : ℕ, (n : ZMod 43) = 0 ↔ 43 ∣ n := fun n =>
    ZMod.natCast_eq_zero_iff n 43
  have h2ne : (2 : ZMod 43) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 43).mp h
    norm_num at this
  have hU0_of_V0 : (V : ZMod 43) = 0 → (U : ZMod 43) = 0 := by
    intro hV0
    rcases h with h | h | h
    · rw [h, hV0]
    · rw [h, hV0, mul_zero]
    · have h2 : (2 : ZMod 43) * (U : ZMod 43) = 0 := by rw [← h, hV0]
      exact (mul_eq_zero.mp h2).resolve_left h2ne
  have hV0_of_U0 : (U : ZMod 43) = 0 → (V : ZMod 43) = 0 := by
    intro hU0
    rcases h with h | h | h
    · rw [← h, hU0]
    · have h2 : (2 : ZMod 43) * (V : ZMod 43) = 0 := by rw [← h, hU0]
      exact (mul_eq_zero.mp h2).resolve_left h2ne
    · rw [h, hU0, mul_zero]
  constructor
  · intro hU
    have hU0 : (U : ZMod 43) = 0 := (hzero U).mpr hU
    have hV : 43 ∣ V := (hzero V).mp (hV0_of_U0 hU0)
    have hg : 43 ∣ U.gcd V := Nat.dvd_gcd hU hV
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hg
    norm_num at hg
  · intro hV
    have hV0 : (V : ZMod 43) = 0 := (hzero V).mpr hV
    have hU : 43 ∣ U := (hzero U).mp (hU0_of_V0 hV0)
    have hg : 43 ∣ U.gcd V := Nat.dvd_gcd hU hV
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hg
    norm_num at hg

/-- **模 `43` 排除定理**：在 `5 ∣ y`、`z = t^5` 的分支上，`43 ∤ x·z`。 -/
theorem not_dvd_43_of_five_dvd_y_and_fifth_power {x y z t : ℕ} (hx : 0 < x) (hy : 0 < y)
    (_hxy : x.Coprime y) (hxz : x.Coprime z) (_hyz : y.Coprime z)
    (heq : x ^ 5 + y ^ 7 = z ^ 11) (hz : z = t ^ 5) (h5y : 5 ∣ y) :
    ¬ 43 ∣ x * z := by
  obtain ⟨hxU, hcop, hfac⟩ := fifth_power_data hx hy hxz heq hz
  have hcases := fortythree_residue_cases hx hxU hcop hfac h5y
  have hnotUV := zmod43_not_dvd_of_cases hcop hcases
  have h43prime : Nat.Prime 43 := by norm_num
  have hnott : ¬ 43 ∣ t := fun h =>
    hnotUV.1 (dvd_trans h (dvd_pow_self t (by norm_num : 11 ≠ 0)))
  have hnotz : ¬ 43 ∣ z := by
    intro h43z
    rw [hz] at h43z
    exact hnott (h43prime.dvd_of_dvd_pow h43z)
  intro h43xz
  rcases h43prime.dvd_mul.mp h43xz with h | h
  · exact hnotUV.2 h
  · exact hnotz h

/-! ## 属三曲线层：提升判据与 `5`-adic 排除 -/

/-- 属三曲线入口恒等式：`4Φ_5(U,V) = 5(U^2 + V^2)^2 - (U - V)^4`。 -/
lemma four_mul_fifthCyclotomic_cast (U V : ℕ) :
    (4 : ℚ) * (fifthCyclotomic U V : ℚ) =
      5 * ((U : ℚ) ^ 2 + (V : ℚ) ^ 2) ^ 2 - ((U : ℚ) - (V : ℚ)) ^ 4 := by
  unfold fifthCyclotomic
  push_cast
  ring

/-- 曲线 `5B^2 = 4A^7 + 25` 的横坐标 `A = b/(125 a^4)`。 -/
def genusThreeA (a b : ℕ) : ℚ := (b : ℚ) / (5 ^ 3 * (a : ℚ) ^ 4)

/-- 曲线纵坐标 `B = 5(U^2 + V^2)/(U - V)^2`。 -/
def genusThreeB (U V : ℕ) : ℚ :=
  5 * ((U : ℚ) ^ 2 + (V : ℚ) ^ 2) / ((U : ℚ) - (V : ℚ)) ^ 2

/-- 提升坐标 `C = (U + V)/(U - V)`；平方条件写作 `2B - 5 = 5C^2`。 -/
def genusThreeC (U V : ℕ) : ℚ :=
  ((U : ℚ) + (V : ℚ)) / ((U : ℚ) - (V : ℚ))

/-- **属三曲线点**：`5 ∣ y` 分支的分解 `U - V = 5^6 a^7`、`Φ_5(U,V) = 5b^7`
给出曲线点 `(A, B)`：`A > 0`、`B > 5`、`5B^2 = 4A^7 + 25`，并附带平方条件
`2B - 5 = 5C^2` 与重构公式 `U = 5^6 a^7 (C+1)/2`、`V = 5^6 a^7 (C-1)/2`。 -/
theorem genusThree_curve {U V a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hV : 0 < V)
    (hUV : V < U) (hS : U - V = 5 ^ 6 * a ^ 7)
    (hH : fifthCyclotomic U V = 5 * b ^ 7) :
    0 < genusThreeA a b ∧ 5 < genusThreeB U V ∧
      5 * genusThreeB U V ^ 2 = 4 * genusThreeA a b ^ 7 + 25 ∧
      2 * genusThreeB U V - 5 = 5 * genusThreeC U V ^ 2 ∧
      (U : ℚ) = 5 ^ 6 * (a : ℚ) ^ 7 * (genusThreeC U V + 1) / 2 ∧
      (V : ℚ) = 5 ^ 6 * (a : ℚ) ^ 7 * (genusThreeC U V - 1) / 2 := by
  have haQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hqval : ((U : ℚ) - (V : ℚ)) = 5 ^ 6 * (a : ℚ) ^ 7 := by
    rw [← Nat.cast_sub hUV.le, hS]
    push_cast
    ring
  have hqpos : 0 < (U : ℚ) - (V : ℚ) := by
    rw [hqval]
    positivity
  have hqne : (U : ℚ) - (V : ℚ) ≠ 0 := hqpos.ne'
  have hq4 : ((U : ℚ) - (V : ℚ)) ^ 4 = (5 : ℚ) ^ 24 * (a : ℚ) ^ 28 := by
    rw [hqval]
    ring
  have hHc : (fifthCyclotomic U V : ℚ) = 5 * (b : ℚ) ^ 7 := by
    rw [hH]
    push_cast
    ring
  have hA7 : genusThreeA a b ^ 7 =
      25 * (fifthCyclotomic U V : ℚ) / ((U : ℚ) - (V : ℚ)) ^ 4 := by
    have hXne : (5 : ℚ) ^ 3 * (a : ℚ) ^ 4 ≠ 0 := by positivity
    have hYne : (5 : ℚ) ^ 24 * (a : ℚ) ^ 28 ≠ 0 := by positivity
    simp only [genusThreeA]
    rw [hHc, hq4]
    field_simp
    ring
  have hident : (4 : ℚ) * (fifthCyclotomic U V : ℚ) =
      5 * ((U : ℚ) ^ 2 + (V : ℚ) ^ 2) ^ 2 - ((U : ℚ) - (V : ℚ)) ^ 4 :=
    four_mul_fifthCyclotomic_cast U V
  have hcurve : 5 * genusThreeB U V ^ 2 = 4 * genusThreeA a b ^ 7 + 25 := by
    simp only [genusThreeB]
    rw [hA7]
    field_simp
    nlinarith [hident]
  refine ⟨?_, ?_, hcurve, ?_, ?_, ?_⟩
  · simp only [genusThreeA]
    positivity
  · have hposU : (0 : ℚ) < (U : ℚ) := by exact_mod_cast (lt_trans hV hUV)
    have hposV : (0 : ℚ) < (V : ℚ) := by exact_mod_cast hV
    have hq2 : (0 : ℚ) < ((U : ℚ) - (V : ℚ)) ^ 2 := pow_pos hqpos 2
    have hnum : 0 < ((U : ℚ) ^ 2 + (V : ℚ) ^ 2) - ((U : ℚ) - (V : ℚ)) ^ 2 := by
      nlinarith [hposU, hposV]
    simp only [genusThreeB]
    have hsplit : 5 * ((U : ℚ) ^ 2 + (V : ℚ) ^ 2) / ((U : ℚ) - (V : ℚ)) ^ 2 - 5 =
        5 * (((U : ℚ) ^ 2 + (V : ℚ) ^ 2) - ((U : ℚ) - (V : ℚ)) ^ 2) /
          ((U : ℚ) - (V : ℚ)) ^ 2 := by
      field_simp
    have hpos : 0 < 5 * (((U : ℚ) ^ 2 + (V : ℚ) ^ 2) - ((U : ℚ) - (V : ℚ)) ^ 2) /
        ((U : ℚ) - (V : ℚ)) ^ 2 := div_pos (by linarith) hq2
    linarith
  · simp only [genusThreeB, genusThreeC]
    field_simp
    ring
  · have hC1 : genusThreeC U V + 1 = 2 * (U : ℚ) / ((U : ℚ) - (V : ℚ)) := by
      simp only [genusThreeC]
      field_simp
      ring
    rw [hC1, hqval]
    field_simp
  · have hC1 : genusThreeC U V - 1 = 2 * (V : ℚ) / ((U : ℚ) - (V : ℚ)) := by
      simp only [genusThreeC]
      field_simp
      ring
    rw [hC1, hqval]
    field_simp

/-- **提升判据**：曲线点 `(A, B)`、`A` 的分解形式与平方条件一旦由整数
`U = 5^6 a^7 (C+1)/2`、`V = 5^6 a^7 (C-1)/2` 重构，则 `Φ_5(U,V) = 5b^7`
自动成立。于是提升的唯一额外内容是 `U` 必须是 `11` 次幂（`U = t^11`）。 -/
theorem lift_criterion {a b U V : ℕ} (ha : 0 < a) {A B C : ℚ}
    (hA : A = (b : ℚ) / (5 ^ 3 * (a : ℚ) ^ 4))
    (hcurve : 5 * B ^ 2 = 4 * A ^ 7 + 25)
    (hsq : 2 * B - 5 = 5 * C ^ 2)
    (hU : (U : ℚ) = 5 ^ 6 * (a : ℚ) ^ 7 * (C + 1) / 2)
    (hV : (V : ℚ) = 5 ^ 6 * (a : ℚ) ^ 7 * (C - 1) / 2) :
    fifthCyclotomic U V = 5 * b ^ 7 := by
  have haQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hdiff : (U : ℚ) - (V : ℚ) = 5 ^ 6 * (a : ℚ) ^ 7 := by
    rw [hU, hV]
    ring
  have hsum : (U : ℚ) + (V : ℚ) = 5 ^ 6 * (a : ℚ) ^ 7 * C := by
    rw [hU, hV]
    ring
  have hW : (U : ℚ) ^ 2 + (V : ℚ) ^ 2 = (5 ^ 6 * (a : ℚ) ^ 7) ^ 2 * (C ^ 2 + 1) / 2 := by
    nlinarith [hdiff, hsum]
  have hBval : B = 5 * (C ^ 2 + 1) / 2 := by linarith
  have hA7 : A ^ 7 = (b : ℚ) ^ 7 / (5 ^ 21 * (a : ℚ) ^ 28) := by
    rw [hA]
    field_simp
  have hC2 : (C ^ 2 + 1) ^ 2 = (16 * A ^ 7 + 100) / 125 := by
    have h1 : 5 * (5 * (C ^ 2 + 1) / 2) ^ 2 = 4 * A ^ 7 + 25 := by
      rw [← hBval]
      exact hcurve
    nlinarith [h1]
  have hW3 : ((U : ℚ) ^ 2 + (V : ℚ) ^ 2) ^ 2 = (5 ^ 6 * (a : ℚ) ^ 7) ^ 4 * (C ^ 2 + 1) ^ 2 / 4 := by
    rw [hW]
    ring
  have hE : 5 * ((U : ℚ) ^ 2 + (V : ℚ) ^ 2) ^ 2 - ((U : ℚ) - (V : ℚ)) ^ 4 =
      4 * (5 ^ 6 * (a : ℚ) ^ 7) ^ 4 * A ^ 7 / 25 := by
    rw [hW3, hdiff, hC2]
    field_simp
    ring
  have hkey : 5 * ((U : ℚ) ^ 2 + (V : ℚ) ^ 2) ^ 2 - ((U : ℚ) - (V : ℚ)) ^ 4 =
      20 * (b : ℚ) ^ 7 := by
    rw [hE, hA7]
    field_simp
    ring
  have h4 : (4 : ℚ) * (fifthCyclotomic U V : ℚ) = 20 * (b : ℚ) ^ 7 := by
    rw [four_mul_fifthCyclotomic_cast]
    exact hkey
  have h5 : (fifthCyclotomic U V : ℚ) = 5 * (b : ℚ) ^ 7 := by linarith
  exact_mod_cast h5

/-- **`5`-adic 排除**：`A = b/(125 a^4)`、`5 ∤ b` 时 `A` 不是 `5`-adic 整数：
任何 `A = m/n` 的表示都迫使 `5 ∣ n`。因此属三曲线上 `A` 为 `5`-adic 整数的
有理点不能提升回 `5 ∣ y` 分支的本原解。 -/
theorem genusThreeA_not_five_adic_integral {a b : ℕ} (ha : 0 < a) (h5b : ¬ 5 ∣ b) :
    ¬ ∃ m n : ℕ, n ≠ 0 ∧ ¬ 5 ∣ n ∧ (m : ℚ) / (n : ℚ) = genusThreeA a b := by
  rintro ⟨m, n, hn0, h5n, heq⟩
  have haQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  have hXQ : (5 : ℚ) ^ 3 * (a : ℚ) ^ 4 ≠ 0 := by positivity
  have heq' : (m : ℚ) / (n : ℚ) = (b : ℚ) / (5 ^ 3 * (a : ℚ) ^ 4) := by
    simpa [genusThreeA] using heq
  have hcross : (m : ℚ) * (5 ^ 3 * (a : ℚ) ^ 4) = (b : ℚ) * (n : ℚ) := by
    field_simp at heq'
    linarith
  have hmain : m * (5 ^ 3 * a ^ 4) = b * n := by
    exact_mod_cast hcross
  have hdvd : 5 ∣ b * n := ⟨m * (25 * a ^ 4), by rw [← hmain]; ring⟩
  rcases (show Nat.Prime 5 by norm_num).dvd_mul.mp hdvd with h | h
  · exact h5b h
  · exact h5n h

/-- 模 `5`：`z^7 = 1` 在 `F_5` 中只有 `z = 1`（七次幂映射是 `F_5^×` 的双射）。 -/
lemma zmod5_eq_one_of_seventh_pow {z : ZMod 5} (h : z ^ 7 = 1) : z = 1 := by
  revert h
  revert z
  decide

/-- 模 `5`：`5 ∤ z` 时 `z^4 = 1`（`F_5^×` 的阶为 `4`）。 -/
lemma zmod5_pow_four_eq_one {z : ZMod 5} (h : z ≠ 0) : z ^ 4 = 1 := by
  revert z
  decide

/-- **`b ≡ 1 (mod 5)`**：`5 ∣ y` 分支上分解式 `Φ_5(U,V) = 5b^7` 的 `b` 满足
`b ≡ 1 (mod 5)`。由恒等式 `Φ_5(U,V) = 5V^4 + (U-V)(...)` 得 `b^7 ≡ V^4`，
再用 `5 ∤ V` 时 `V^4 ≡ 1` 与 `F_5^×` 中七次幂是双射得到。 -/
theorem b_mod_five {U V a b : ℕ} (hUV : V ≤ U) (hcop : U.Coprime V)
    (hS : U - V = 5 ^ 6 * a ^ 7) (hH : fifthCyclotomic U V = 5 * b ^ 7) :
    b % 5 = 1 := by
  have h5S : 5 ∣ U - V := by
    rw [hS]
    exact ⟨5 ^ 5 * a ^ 7, by ring⟩
  have h5V : ¬ 5 ∣ V := not_five_dvd_right_of_coprime hUV hcop h5S
  set K : ℤ := (U : ℤ) ^ 3 + 2 * (U : ℤ) ^ 2 * (V : ℤ) +
    3 * (U : ℤ) * (V : ℤ) ^ 2 + 4 * (V : ℤ) ^ 3 with hKdef
  have hK : (fifthCyclotomic U V : ℤ) = 5 * (V : ℤ) ^ 4 + ((U - V : ℕ) : ℤ) * K := by
    have h := fifthCyclotomic_eq_sub_mul hUV
    have hc := congrArg (fun n : ℕ => (n : ℤ)) h
    push_cast at hc
    exact hc
  have hHZ : (fifthCyclotomic U V : ℤ) = 5 * (b : ℤ) ^ 7 := by
    rw [hH]
    push_cast
    ring
  have hSZ : ((U - V : ℕ) : ℤ) = (5 : ℤ) ^ 6 * (a : ℤ) ^ 7 := by
    rw [hS]
    push_cast
    ring
  have hid : (b : ℤ) ^ 7 = (V : ℤ) ^ 4 + (5 : ℤ) ^ 5 * (a : ℤ) ^ 7 * K := by
    rw [hHZ, hSZ] at hK
    have h5 : (5 : ℤ) * (b : ℤ) ^ 7 = (5 : ℤ) * ((V : ℤ) ^ 4 + (5 : ℤ) ^ 5 * (a : ℤ) ^ 7 * K) := by
      rw [hK]
      ring
    exact mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) h5
  have hb7 : ((b : ZMod 5)) ^ 7 = ((V : ZMod 5)) ^ 4 := by
    have hc := congrArg (fun z : ℤ => (z : ZMod 5)) hid
    push_cast at hc
    rw [show (3125 : ZMod 5) = 0 from by decide] at hc
    simpa using hc
  have hV4 : ((V : ZMod 5)) ^ 4 = 1 := by
    refine zmod5_pow_four_eq_one ?_
    intro h
    exact h5V ((ZMod.natCast_eq_zero_iff V 5).mp h)
  have hb1 : ((b : ZMod 5)) = 1 := zmod5_eq_one_of_seventh_pow (by rw [hb7, hV4])
  have hval := congrArg ZMod.val hb1
  rw [ZMod.val_natCast] at hval
  rw [show (1 : ZMod 5).val = 1 from by decide] at hval
  exact hval

/-- **分支方程**：`5 ∣ y` 分支等价于单个显式方程（`ℤ` 上）
`b^7 = t^44 - 2·5^6 a^7 t^33 + 2·5^12 a^14 t^22 - 5^18 a^21 t^11 + 5^23 a^28`。 -/
theorem branch_equation {x a b t : ℕ} (hxt : x ≤ t ^ 11)
    (hS : t ^ 11 - x = 5 ^ 6 * a ^ 7) (hH : fifthCyclotomic (t ^ 11) x = 5 * b ^ 7) :
    (b : ℤ) ^ 7 = (t : ℤ) ^ 44 - 2 * 5 ^ 6 * (a : ℤ) ^ 7 * (t : ℤ) ^ 33 +
      2 * 5 ^ 12 * (a : ℤ) ^ 14 * (t : ℤ) ^ 22 - 5 ^ 18 * (a : ℤ) ^ 21 * (t : ℤ) ^ 11 +
      5 ^ 23 * (a : ℤ) ^ 28 := by
  have hx : (x : ℤ) = (t : ℤ) ^ 11 - 5 ^ 6 * (a : ℤ) ^ 7 := by
    have h : ((t ^ 11 : ℕ) : ℤ) - (x : ℤ) = ((5 ^ 6 * a ^ 7 : ℕ) : ℤ) := by
      rw [← Nat.cast_sub hxt, hS]
    push_cast at h
    linarith
  have hpoly : (fifthCyclotomic (t ^ 11) x : ℤ) =
      5 * ((t : ℤ) ^ 44 - 2 * 5 ^ 6 * (a : ℤ) ^ 7 * (t : ℤ) ^ 33 +
        2 * 5 ^ 12 * (a : ℤ) ^ 14 * (t : ℤ) ^ 22 - 5 ^ 18 * (a : ℤ) ^ 21 * (t : ℤ) ^ 11 +
        5 ^ 23 * (a : ℤ) ^ 28) := by
    unfold fifthCyclotomic
    push_cast
    rw [hx]
    ring
  have hHZ : (fifthCyclotomic (t ^ 11) x : ℤ) = 5 * (b : ℤ) ^ 7 := by
    rw [hH]
    push_cast
    ring
  have h5 : (5 : ℤ) * (b : ℤ) ^ 7 =
      5 * ((t : ℤ) ^ 44 - 2 * 5 ^ 6 * (a : ℤ) ^ 7 * (t : ℤ) ^ 33 +
        2 * 5 ^ 12 * (a : ℤ) ^ 14 * (t : ℤ) ^ 22 - 5 ^ 18 * (a : ℤ) ^ 21 * (t : ℤ) ^ 11 +
        5 ^ 23 * (a : ℤ) ^ 28) := by
    rw [← hHZ]
    exact hpoly
  exact mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) h5

/-- **分支还原**：任意满足 `x = t^11 - 5^6 a^7 ≥ 0` 与 `Φ_5(t^11, x) = 5b^7` 的
数据都自动满足原方程 `x^5 + (5ab)^7 = (t^5)^11`。与 `branch_equation` 合起来
说明：`5 ∣ y`、`z = t^5` 分支的解集恰好是分支方程的解集（互素条件另计）。 -/
theorem solution_of_branch_data {a b t : ℕ} (hlt : 5 ^ 6 * a ^ 7 ≤ t ^ 11)
    (hH : fifthCyclotomic (t ^ 11) (t ^ 11 - 5 ^ 6 * a ^ 7) = 5 * b ^ 7) :
    (t ^ 11 - 5 ^ 6 * a ^ 7) ^ 5 + (5 * a * b) ^ 7 = (t ^ 5) ^ 11 := by
  have hsub : t ^ 11 - (t ^ 11 - 5 ^ 6 * a ^ 7) = 5 ^ 6 * a ^ 7 := by omega
  have hle : t ^ 11 - 5 ^ 6 * a ^ 7 ≤ t ^ 11 := by omega
  have hfac : (t ^ 11 - (t ^ 11 - 5 ^ 6 * a ^ 7)) *
      fifthCyclotomic (t ^ 11) (t ^ 11 - 5 ^ 6 * a ^ 7) = (5 * a * b) ^ 7 := by
    rw [hsub, hH]
    ring
  have hiden := sub_mul_fifthCyclotomic hle
  rw [hfac] at hiden
  have hle2 : (t ^ 11 - 5 ^ 6 * a ^ 7) ^ 5 ≤ (t ^ 11) ^ 5 :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) 5
  have hpow : (t ^ 11) ^ 5 = (t ^ 5) ^ 11 := by ring
  have hkey : (t ^ 11) ^ 5 = (t ^ 11 - 5 ^ 6 * a ^ 7) ^ 5 + (5 * a * b) ^ 7 := by omega
  rw [hpow] at hkey
  exact hkey.symm

/-- **`5 ∣ y` 分支的完整出口**：原方程 `x^5 + y^7 = z^11`、`z = t^5` 的本原解
在 `5 ∣ y` 时给出分解 `x = t^11 - 5^6 a^7`、`Φ_5 = 5b^7`（分支方程），新的同余
`b ≡ 1 (mod 5)`，以及曲线点 `(A, B)` 与 `11` 次幂提升数据
`t^11 = 5^6 a^7 (C+1)/2`。 -/
theorem genus_three_of_fifth_power {x y z t : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxz : x.Coprime z) (heq : x ^ 5 + y ^ 7 = z ^ 11) (hz : z = t ^ 5) (h5y : 5 ∣ y) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ¬ 5 ∣ b ∧ b % 5 = 1 ∧
      t ^ 11 - x = 5 ^ 6 * a ^ 7 ∧ fifthCyclotomic (t ^ 11) x = 5 * b ^ 7 ∧
      0 < genusThreeA a b ∧ 5 < genusThreeB (t ^ 11) x ∧
      5 * genusThreeB (t ^ 11) x ^ 2 = 4 * genusThreeA a b ^ 7 + 25 ∧
      2 * genusThreeB (t ^ 11) x - 5 = 5 * genusThreeC (t ^ 11) x ^ 2 ∧
      (t : ℚ) ^ 11 = 5 ^ 6 * (a : ℚ) ^ 7 * (genusThreeC (t ^ 11) x + 1) / 2 := by
  obtain ⟨hxU, hcop, hfac⟩ := fifth_power_data hx hy hxz heq hz
  obtain ⟨a, b, ha, hb, h5b, hS, hH, _hy⟩ :=
    five_dvd_y_decomposition hx hxU hcop hfac h5y
  obtain ⟨hApos, hBgt, hcurve, hsq, hU, _hV⟩ := genusThree_curve ha hb hx hxU hS hH
  have hbmod : b % 5 = 1 := b_mod_five hxU.le hcop hS hH
  refine ⟨a, b, ha, hb, h5b, hbmod, hS, hH, hApos, hBgt, hcurve, hsq, ?_⟩
  have hcast : ((t ^ 11 : ℕ) : ℚ) = (t : ℚ) ^ 11 := by push_cast; ring
  rw [← hcast]
  exact hU

end FormalDerivative
