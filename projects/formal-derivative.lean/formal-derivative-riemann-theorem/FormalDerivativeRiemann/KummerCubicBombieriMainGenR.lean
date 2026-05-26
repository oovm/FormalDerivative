import FormalDerivativeRiemann.KummerCubicBombieriCountGen
import FormalDerivativeRiemann.KummerCubicBombieriExistenceGen
import FormalDerivativeRiemann.KummerCubicBombieriWNonzeroGen
import FormalDerivativeRiemann.KummerCubicBombieriVanishingGen
import FormalDerivativeRiemann.KummerCubicBombieriParams

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 主上界：任意次数、任意特征（`p ≠ 3`）的参数化（逻辑块 S35）

S29 的参数化取 `n = p^{3k}`、`m = p^{3k−1}+1`（即 `m ≈ n/p`），碰撞余量
`p^{3k−1}(p−d+1) − (2d+1)` 要求 `d ≤ p`。本块改用

`n = p^s`、`m = p^{s−r} + d`、`E = s + r`、`j = s − r`、`q = p^{2s}`

（`r ≥ 1` 为“余量阶”）。则

* `p^E·m = p^{2s} + d·p^{s+r} = q + d·p^r·n`，故 `poleOrder W ≤ q + (3dp^r+1)n`；
* 碰撞余量恰为 `p^{s−r}(d(p^r−1)+1) − (d²+2)`：取 `r` 足够大（或 `s−r` 足够大）
  即对**任意** `d` 为正；
* `3 ∤ p` 时只需 `s ± r` 为偶数即可保证 `3 ∣ p^{s±r}−1`
  （`p² ≡ 1 (mod 3)`）。

于是得到 `N ≤ q + (3dp^r+1)√q + d`，不再有 `d ≤ p` 与 `p ≡ 1 (mod 3)` 的限制。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

/-! ## 参数算术 -/

/-- `3 ∤ p`、`m` 任意 ⇒ `3 ∣ p^{2m} − 1`（`p² ≡ 1 (mod 3)`）。 -/
theorem three_dvd_pow_two_mul_sub_one {p : ℕ} (hp : p % 3 ≠ 0) (m : ℕ) :
    3 ∣ p ^ (2 * m) - 1 := by
  have hp2mod : p ^ 2 % 3 = 1 := by
    have hcases : p % 3 = 1 ∨ p % 3 = 2 := by
      have := Nat.mod_lt p (by norm_num : 0 < 3)
      omega
    rcases hcases with h | h
    · rw [pow_two, Nat.mul_mod, h]
    · rw [pow_two, Nat.mul_mod, h]
  have hmod : ((p ^ 2) ^ m) % 3 = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih, hp2mod]
  have hdiv : 3 ∣ (p ^ 2) ^ m - 1 := by
    have h := Nat.div_add_mod ((p ^ 2) ^ m) 3
    rw [hmod] at h
    exact ⟨(p ^ 2) ^ m / 3, by omega⟩
  rw [pow_mul]
  exact hdiv

/-- **碰撞条件（一般参数）**：
`p^{s−r}·p^s + (p^{s−r}+d) + d + 2 < (p^{s−r}+d)(p^s − d + 2)`，
其等价余量为 `p^{s−r}(d(p^r−1)+1) > d²+2`。 -/
theorem collision_params_gen_r {p s r d : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r) (hsr : r ≤ s)
    (hd2 : 2 ≤ d) (h2dn : 2 * d + 2 ≤ p ^ s)
    (hcoll : d ^ 2 + 2 < p ^ (s - r) * (d * (p ^ r - 1) + 1)) :
    p ^ (s - r) * p ^ s + (p ^ (s - r) + d) + d + 2
      < (p ^ (s - r) + d) * (p ^ s - d + 2) := by
  set a := p ^ (s - r) with ha
  set t := p ^ r with ht
  have ht_eq : p ^ s = a * t := by
    rw [ha, ht, ← pow_add]
    congr 1
    omega
  have hcoll' : d ^ 2 + 2 < a * (d * (t - 1) + 1) := by
    rw [ha, ht]
    exact hcoll
  have hdt : d ≤ p ^ s := by omega
  -- 把 `d` 写成 `e + 2`，消除所有自然数减法
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have htpos : 1 ≤ t := by
    rw [ht]
    exact Nat.one_le_pow _ _ (by omega)
  have ht'' : t = (t - 1) + 1 := by omega
  have hcoll'' : (e + 2) ^ 2 + 2 < a * ((e + 2) * (t - 1) + 1) := by
    simpa using hcoll'
  have hsub : p ^ s - (e + 2) + 2 = p ^ s - e := by omega
  rw [hsub, Nat.mul_sub, Nat.lt_sub_iff_add_lt, ht_eq]
  have hkey : a * (a * t) + (a + (e + 2)) + (e + 2) + 2 + (a + (e + 2)) * e
        + a * ((e + 2) * (t - 1) + 1)
      = (a + (e + 2)) * (a * t) + ((e + 2) ^ 2 + 2) := by
    have h2 : 1 + (t - 1) - 1 = t - 1 := by omega
    rw [ht'']
    ring_nf
    rw [h2]
    ring
  omega

/-- **极点阶算术（一般参数）**：
`n + p^E(m+2d) = q + (3dp^r+1)·n`
（`n = p^s`、`m = p^{s−r}+d`、`E = s+r`、`q = p^{2s}`）。 -/
theorem poleOrder_bound_arith_gen_r {p s r d : ℕ} (hsr : r ≤ s) :
    p ^ s + p ^ (s + r) * (p ^ (s - r) + d + 2 * d)
      = p ^ (2 * s) + (3 * d * p ^ r + 1) * p ^ s := by
  have h2s : p ^ (s + r) * p ^ (s - r) = p ^ (2 * s) := by
    rw [← pow_add]
    congr 1
    omega
  have heq : p ^ (s + r) * (p ^ (s - r) + d + 2 * d)
      = p ^ (2 * s) + 3 * d * p ^ (s + r) := by
    rw [show p ^ (s - r) + d + 2 * d = p ^ (s - r) + 3 * d by ring,
      mul_add, h2s]
    ring
  have hps : p ^ (s + r) = p ^ r * p ^ s := by
    rw [pow_add]
    ring
  have hrhs : (3 * d * p ^ r + 1) * p ^ s = 3 * d * p ^ (s + r) + p ^ s := by
    rw [add_mul, one_mul, hps]
    ring
  rw [heq, hrhs]
  ring

/-! ## 主上界 -/

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **主上界（任意 `d`、任意 `p ≠ 3`）**：`deg D = d`（`3 ∤ d`、`2 ≤ d`）、
`#F = p^{2s}` 时，若碰撞余量与整除性满足，则
`#{(x,y) : y³ = D(x)} ≤ q + (3dp^r+1)√q + d`。 -/
theorem pointCount_le_sqrt_gen_r {D : F[X]} {d s r : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.natDegree = d) (hd : d % 3 ≠ 0) (hd2 : 2 ≤ d)
    (hr : 1 ≤ r) (hsr : r ≤ s)
    (h2dn : 2 * d + 2 ≤ p ^ s)
    (hcoll : d ^ 2 + 2 < p ^ (s - r) * (d * (p ^ r - 1) + 1))
    (h3j : 3 ∣ p ^ (s - r) - 1) (h3E : 3 ∣ p ^ (s + r) - 1)
    (hcard : Fintype.card F = p ^ (2 * s))
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0) :
    ((Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = D.eval pt.1)).card : ℝ)
      ≤ (Fintype.card F : ℝ) + (3 * d * p ^ r + 1) * Real.sqrt (Fintype.card F) + d := by
  classical
  have hpp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hpp.two_le
  set n := p ^ s with hn_def
  set m := p ^ (s - r) + d with hm_def
  set E := s + r with hE_def
  set j := s - r with hj_def
  have hjpos : 0 < p ^ j := pow_pos hpp.pos j
  have hEpos : 0 < p ^ E := pow_pos hpp.pos E
  have hn2d : 2 * d ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have hn_lt : n < p ^ E := by
    rw [hn_def, hE_def]
    exact Nat.pow_lt_pow_right hpp.one_lt (by omega)
  have hPd : 2 * d ≤ p ^ j * n + m + 2 * d := by omega
  have hcoll' : p ^ j * n + m + d + 2 < m * (n - d + 2) := by
    simpa only [hn_def, hm_def, hj_def, add_assoc] using
      collision_params_gen_r (p := p) (s := s) (r := r) (d := d) hp2 hr hsr hd2 h2dn hcoll
  have hPlt : p ^ j * n + m + 2 * d - d + 2 < m * (n - d + 2) := by
    have h1 : p ^ j * n + m + 2 * d - d + 2 = p ^ j * n + m + d + 2 := by omega
    rw [h1]
    exact hcoll'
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
    have hEj : E + j = 2 * s := by omega
    rw [hEj]
    exact hcard
  have hN : (Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = D.eval pt.1)).card
      ≤ CFunc3.poleOrder (CFunc3.WofGen p d E m c) + d :=
    CFunc3.pointCount_le_gen (D := D) hD hd hWne hω h3F hvan
  have hpole : CFunc3.poleOrder (CFunc3.WofGen p d E m c) ≤ n + p ^ E * (m + 2 * d) :=
    CFunc3.poleOrder_Wof_le_gen (D := D) hD hd p h3E (c := c) hc_bound
  have harith : n + p ^ E * (m + 2 * d) = p ^ (2 * s) + (3 * d * p ^ r + 1) * n := by
    simpa only [hn_def, hm_def, hE_def] using
      poleOrder_bound_arith_gen_r (p := p) (s := s) (r := r) (d := d) hsr
  have hpole' : CFunc3.poleOrder (CFunc3.WofGen p d E m c)
      ≤ p ^ (2 * s) + (3 * d * p ^ r + 1) * p ^ s := by
    calc CFunc3.poleOrder (CFunc3.WofGen p d E m c) ≤ n + p ^ E * (m + 2 * d) := hpole
      _ = p ^ (2 * s) + (3 * d * p ^ r + 1) * n := harith
      _ = p ^ (2 * s) + (3 * d * p ^ r + 1) * p ^ s := by rw [hn_def]
  have hnat : (Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = D.eval pt.1)).card
      ≤ p ^ (2 * s) + (3 * d * p ^ r + 1) * p ^ s + d := by
    omega
  have hsqrt : Real.sqrt (p ^ (2 * s) : ℝ) = (p ^ s : ℝ) := by
    have hnat2 : p ^ (2 * s) = p ^ s * p ^ s := by
      rw [← pow_add]
      congr 1
      omega
    have harg : ((p : ℝ) ^ (2 * s)) = ((p : ℝ) ^ s) * ((p : ℝ) ^ s) := by
      rw [← pow_add]
      congr 1
      omega
    rw [harg]
    exact Real.sqrt_mul_self (by positivity)
  calc ((Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = D.eval pt.1)).card : ℝ)
      ≤ (p ^ (2 * s) : ℝ) + ((3 * d * p ^ r + 1 : ℕ) : ℝ) * (p ^ s : ℝ) + d := by
        exact_mod_cast hnat
    _ = (Fintype.card F : ℝ) + (3 * d * p ^ r + 1) * Real.sqrt (Fintype.card F) + d := by
        have h1 : (Fintype.card F : ℝ) = (p : ℝ) ^ (2 * s) := by
          rw [hcard, Nat.cast_pow]
        have h2 : Real.sqrt (Fintype.card F) = (p : ℝ) ^ s := by
          rw [hcard, Nat.cast_pow, hsqrt]
        rw [h2, h1]
        push_cast
        first | ring | exact Nat.cast_pow p (2 * s)

end FormalDerivativeRiemann
