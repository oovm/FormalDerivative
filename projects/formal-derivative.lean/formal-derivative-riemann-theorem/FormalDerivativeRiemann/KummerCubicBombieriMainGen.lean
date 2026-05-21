import FormalDerivativeRiemann.KummerCubicBombieriCountGen
import FormalDerivativeRiemann.KummerCubicBombieriExistenceGen
import FormalDerivativeRiemann.KummerCubicBombieriWNonzeroGen
import FormalDerivativeRiemann.KummerCubicBombieriVanishingGen
import FormalDerivativeRiemann.KummerCubicBombieriParams

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 主上界：`y³ = D(x)` 的点数（任意次数，逻辑块 S29）

取 `q = p^{6k}`、`n = p^{3k}`、`m = p^{3k−1}+1`、`E = 3k+1`、`j = 3k−1`。
与 `d = 4` 的差别：

* 单项式权重的缺失值补偿 `m + 2d`（而非 `m + 2`），于是
  `n + p^E(m+2d) = q + (2dp + p + 1)·n`；
* 碰撞条件变为 `p^j n + m + d + 2 < m(n−d+2)`，等价于
  `p^{3k−1}(p−d+1) > 2d+1`；由 `d ≤ p` 与 `p^{3k−1} ≥ p^2` 保证。

于是 `#{(x,y) : y³ = D(x)} ≤ q + (2dp+p+1)√q + d`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

/-! ## 参数算术 -/

/-- `p ≡ 1 (mod 3)`、`p` 素数 ⇒ `3 ≤ p`（主定理中的弱化形式）。 -/
theorem three_le_of_prime_mod_three {p : ℕ} (hp : p % 3 = 1) (hpp : p.Prime) : 3 ≤ p := by
  have hp7 := prime_mod_three_eq_one_ge_seven hp hpp
  omega

/-- `d ≤ p`、`k ≥ 1` ⇒ `2d ≤ p^{3k}`。 -/
theorem pow_three_k_ge_two_d {p d k : ℕ} (hpp : p.Prime) (hk : 1 ≤ k) (hdp : d ≤ p) :
    2 * d ≤ p ^ (3 * k) := by
  have hp2 : 2 ≤ p := hpp.two_le
  calc 2 * d ≤ 2 * p := Nat.mul_le_mul_left 2 hdp
    _ ≤ p * p := by nlinarith
    _ = p ^ 2 := by ring
    _ ≤ p ^ (3 * k) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **碰撞条件（任意 `d`）**：
`p^{3k−1}·p^{3k} + (p^{3k−1}+1) + d + 2 < (p^{3k−1}+1)(p^{3k}−d+2)`
（等价于 `p^{3k−1}(p−d+1) > 2d+1`）。 -/
theorem collision_params_gen {p d k : ℕ} (hp3 : 3 ≤ p) (hk : 1 ≤ k)
    (hd2 : 2 ≤ d) (hdp : d ≤ p) :
    p ^ (3 * k - 1) * p ^ (3 * k) + (p ^ (3 * k - 1) + 1) + d + 2
      < (p ^ (3 * k - 1) + 1) * (p ^ (3 * k) - d + 2) := by
  set a := p ^ (3 * k - 1) with ha
  set t := p ^ (3 * k) with ht
  have ht_eq : t = a * p := by
    rw [ha, ht, ← pow_succ, show 3 * k - 1 + 1 = 3 * k by omega]
  have ha2 : p ^ 2 ≤ a := by
    rw [ha]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hkey : 2 * d + 1 < a * (p - d + 1) := by
    have h1 : p ^ 2 ≤ a := ha2
    have h2 : 1 ≤ p - d + 1 := by omega
    have h3 : p ^ 2 * 1 ≤ a * (p - d + 1) := Nat.mul_le_mul h1 h2
    have h4 : 2 * d + 1 ≤ 2 * p + 1 := by omega
    have h5 : 2 * p + 1 < p ^ 2 := by nlinarith
    omega
  have hap : a * p = a * (d - 1) + a * (p - d + 1) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hmain : a * (d - 1) + (2 * d + 1) < t := by
    rw [ht_eq]
    omega
  have hdt : d ≤ t := by
    calc d ≤ p := hdp
      _ = p ^ 1 := by ring
      _ ≤ p ^ (3 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsub : t - d + 2 = t - (d - 2) := by omega
  rw [hsub, Nat.mul_sub]
  rw [Nat.lt_sub_iff_add_lt]
  have hLHS : a * t + (a + 1) + d + 2 + (a + 1) * (d - 2)
      = a * t + a * (d - 1) + 2 * d + 1 := by
    have h1 : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
    have h2 : d - 2 + 2 = d := Nat.sub_add_cancel hd2
    nlinarith
  have hRHS : (a + 1) * t = a * t + t := by ring
  rw [hLHS, hRHS]
  omega

/-- **极点阶算术（任意 `d`）**：`n + p^E(m+2d) = q + (2dp+p+1)·n`
（`n = p^{3k}`、`m = p^{3k−1}+1`、`E = 3k+1`、`q = p^{6k}`）。 -/
theorem poleOrder_bound_arith_gen {p d k : ℕ} (hpp : p.Prime) (hk : 1 ≤ k) :
    p ^ (3 * k) + p ^ (3 * k + 1) * (p ^ (3 * k - 1) + 1 + 2 * d)
      = p ^ (6 * k) + (2 * d * p + p + 1) * p ^ (3 * k) := by
  have h6 : 3 * k + 1 + (3 * k - 1) = 6 * k := by omega
  have hsum : p ^ (3 * k + 1) * p ^ (3 * k - 1) = p ^ (6 * k) := by
    rw [← pow_add, h6]
  have heq : p ^ (3 * k + 1) * (p ^ (3 * k - 1) + 1 + 2 * d)
      = p ^ (6 * k) + p ^ (3 * k + 1) * (1 + 2 * d) := by
    rw [show p ^ (3 * k - 1) + 1 + 2 * d = p ^ (3 * k - 1) + (1 + 2 * d) by ring,
      mul_add, hsum]
  have hps : p ^ (3 * k + 1) = p * p ^ (3 * k) := by
    rw [pow_succ']
  have hrhs : (2 * d * p + p + 1) * p ^ (3 * k)
      = 2 * d * p ^ (3 * k + 1) + p * p ^ (3 * k) + p ^ (3 * k) := by
    rw [add_mul, add_mul, one_mul, hps]
    ring
  rw [heq, hrhs]
  ring

/-! ## 主上界 -/

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **主上界（任意 `d`）**：`deg D = d`（`3 ∤ d`、`2 ≤ d ≤ p`）、
`#F = p^{6k}`、`p ≡ 1 (mod 3)` 时
`#{(x,y) : y³ = D(x)} ≤ q + (2dp+p+1)√q + d`。 -/
theorem pointCount_le_sqrt_gen {D : F[X]} {d : ℕ}
    (p k : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.natDegree = d) (hd : d % 3 ≠ 0) (hd2 : 2 ≤ d) (hdp : d ≤ p)
    (hp1 : p % 3 = 1) (hk : 1 ≤ k)
    (hcard : Fintype.card F = p ^ (6 * k))
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0) :
    ((Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = D.eval pt.1)).card : ℝ)
      ≤ (Fintype.card F : ℝ) + (2 * d * p + p + 1) * Real.sqrt (Fintype.card F) + d := by
  classical
  have hpp : p.Prime := Fact.out
  set n := p ^ (3 * k) with hn_def
  set m := p ^ (3 * k - 1) + 1 with hm_def
  set E := 3 * k + 1 with hE_def
  set j := 3 * k - 1 with hj_def
  have hjpos : 0 < p ^ j := pow_pos hpp.pos j
  have hEpos : 0 < p ^ E := pow_pos hpp.pos E
  have h3j : 3 ∣ p ^ j - 1 := three_dvd_pow_sub_one hp1 j
  have h3E : 3 ∣ p ^ E - 1 := three_dvd_pow_sub_one hp1 E
  have hn2d : 2 * d ≤ n := pow_three_k_ge_two_d hpp hk hdp
  have hm1 : 1 ≤ m := by omega
  have hn_lt : n < p ^ E := pow_three_k_lt_succ hpp hk
  have hPd : 2 * d ≤ p ^ j * n + m + 2 * d := by omega
  have hcoll : p ^ j * n + m + d + 2 < m * (n - d + 2) := by
    simpa only [hn_def, hm_def, hj_def, add_assoc] using
      collision_params_gen (p := p) (d := d) (k := k)
        (three_le_of_prime_mod_three hp1 hpp) hk hd2 hdp
  have hPlt : p ^ j * n + m + 2 * d - d + 2 < m * (n - d + 2) := by
    have h1 : p ^ j * n + m + 2 * d - d + 2 = p ^ j * n + m + d + 2 := by omega
    rw [h1]
    exact hcoll
  obtain ⟨b, b', hne, hdelta⟩ :=
    CFunc3.exists_collision_gen (D := D) hD hd p hjpos h3j hn2d hm1 hPd hPlt
  set c : Fin m → CFunc3 D := fun i => (b i).toCFunc D - (b' i).toCFunc D with hc_def
  have hc : ∀ i, c i = (b i).toCFunc D - (b' i).toCFunc D := fun _ => rfl
  have hc_bound : ∀ i, CFunc3.poleOrder (c i) ≤ n := by
    intro i
    have h1 : CFunc3.poleOrder ((b i).toCFunc D) ≤ n :=
      Param3Gen.poleOrder_toCFunc_le hD hd hn2d (b i)
    have h2 : CFunc3.poleOrder (-((b' i).toCFunc D)) ≤ n :=
      (CFunc3.poleOrder_neg _).trans_le (Param3Gen.poleOrder_toCFunc_le hD hd hn2d (b' i))
    have hsub : c i = (b i).toCFunc D + (-((b' i).toCFunc D)) := by
      simp [hc_def, sub_eq_add_neg]
    rw [hsub]
    exact (CFunc3.poleOrder_add_le_gen hD hd _ _).trans (max_le h1 h2)
  have hWne : CFunc3.WofGen p d E m c ≠ 0 := by
    have h := CFunc3.WofGen_sub_ne_zero (D := D) hD hd h3F p hEpos h3E hn2d hn_lt hm1
      (b := b) (b'' := b') hne
    simpa [hc_def] using h
  have hvan : ∀ x y : F, y ^ 3 = D.eval x → CFunc3.eval (CFunc3.WofGen p d E m c) x y = 0 := by
    intro x y hy
    refine CFunc3.eval_WofGen_eq_zero_of_deltaGen_eq (D := D) p hEpos hjpos h3E h3j ?_ hc hdelta x y hy
    have hEj : E + j = 6 * k := by omega
    rw [hEj]
    exact hcard
  have hN : (Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = D.eval pt.1)).card
      ≤ CFunc3.poleOrder (CFunc3.WofGen p d E m c) + d :=
    CFunc3.pointCount_le_gen (D := D) hD hd hWne hω h3F hvan
  have hpole : CFunc3.poleOrder (CFunc3.WofGen p d E m c) ≤ n + p ^ E * (m + 2 * d) :=
    CFunc3.poleOrder_Wof_le_gen (D := D) hD hd p h3E (c := c) hc_bound
  have harith : n + p ^ E * (m + 2 * d) = p ^ (6 * k) + (2 * d * p + p + 1) * n := by
    simpa only [hn_def, hm_def, hE_def] using
      poleOrder_bound_arith_gen (p := p) (d := d) (k := k) hpp hk
  have hpole' : CFunc3.poleOrder (CFunc3.WofGen p d E m c)
      ≤ p ^ (6 * k) + (2 * d * p + p + 1) * p ^ (3 * k) := by
    calc CFunc3.poleOrder (CFunc3.WofGen p d E m c) ≤ n + p ^ E * (m + 2 * d) := hpole
      _ = p ^ (6 * k) + (2 * d * p + p + 1) * n := harith
      _ = p ^ (6 * k) + (2 * d * p + p + 1) * p ^ (3 * k) := by rw [hn_def]
  have hnat : (Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = D.eval pt.1)).card
      ≤ p ^ (6 * k) + (2 * d * p + p + 1) * p ^ (3 * k) + d := by
    omega
  have hsqrt : Real.sqrt (p ^ (6 * k) : ℝ) = (p ^ (3 * k) : ℝ) := by
    have hnat2 : p ^ (6 * k) = p ^ (3 * k) * p ^ (3 * k) := by
      rw [← pow_add]
      congr 1
      omega
    have harg : ((p : ℝ) ^ (6 * k))
        = ((p : ℝ) ^ (3 * k)) * ((p : ℝ) ^ (3 * k)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [harg]
    exact Real.sqrt_mul_self (by positivity)
  calc ((Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = D.eval pt.1)).card : ℝ)
      ≤ (p ^ (6 * k) : ℝ) + ((2 * d * p + p + 1 : ℕ) : ℝ) * (p ^ (3 * k) : ℝ) + d := by
        exact_mod_cast hnat
    _ = (Fintype.card F : ℝ) + (2 * d * p + p + 1) * Real.sqrt (Fintype.card F) + d := by
        have h1 : (Fintype.card F : ℝ) = (p : ℝ) ^ (6 * k) := by
          rw [hcard, Nat.cast_pow]
        have h2 : Real.sqrt (Fintype.card F) = (p : ℝ) ^ (3 * k) := by
          rw [hcard, Nat.cast_pow, hsqrt]
        rw [h2, h1]
        push_cast
        first | ring | exact Nat.cast_pow p (6 * k)

end FormalDerivativeRiemann
