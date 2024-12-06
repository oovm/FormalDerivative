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

end FormalDerivative
