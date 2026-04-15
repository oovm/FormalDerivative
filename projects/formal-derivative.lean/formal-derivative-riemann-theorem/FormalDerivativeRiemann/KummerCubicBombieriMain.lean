import FormalDerivativeRiemann.KummerCubicBombieriParams

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 主上界：`y³ = D(x)` 的点数 `≤ q + (3p+1)√q + 4`（逻辑块 S8b-5b）

取 `q = p^{6k}`、`n = p^{3k}`、`m = p^{3k−1}+1`、`E = 3k+1`、`j = 3k−1`，
把 Bombieri 辅助函数的全部要素串成一条链：

`exists_collision` → `Wof_sub_ne_zero` → `eval_Wof_eq_zero_of_delta_eq`
→ `pointCount_le` → `poleOrder_Wof_le` → `poleOrder_bound_arith`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **主上界**：`deg D = 4`、`#F = p^{6k}`、`p ≡ 1 (mod 3)` 时
`#{(x,y) : y³ = D(x)} ≤ q + (3p+1)√q + 4`。 -/
theorem pointCount_le_sqrt {D : F[X]} (hD : D.natDegree = 4)
    (p k : ℕ) [Fact p.Prime] [CharP F p] (hp1 : p % 3 = 1) (hk : 1 ≤ k)
    (hcard : Fintype.card F = p ^ (6 * k))
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0) :
    ((Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = D.eval pt.1)).card : ℝ)
      ≤ (Fintype.card F : ℝ) + (3 * p + 1) * Real.sqrt (Fintype.card F) + 4 := by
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
  have hn8 : 8 ≤ n := pow_three_k_ge_eight hp1 hpp hk
  have hm1 : 1 ≤ m := by omega
  have hn_lt : n < p ^ E := pow_three_k_lt_succ hpp hk
  have hP8 : 8 ≤ p ^ j * n + m + 2 := by
    have h1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
    have h2 : n ≤ p ^ j * n := Nat.le_mul_of_pos_left n (by omega)
    omega
  have hcoll : p ^ j * n < m * (n - 3) := by
    simpa only [hn_def, hm_def, hj_def] using collision_params (p := p) (k := k) hp1 hpp hk
  have hPlt : p ^ j * n + m + 2 - 2 < m * (n - 2) := by
    have h1 : n - 2 = (n - 3) + 1 := by omega
    have h2 : m * (n - 2) = m * (n - 3) + m := by rw [h1, mul_add, mul_one]
    have h3 : p ^ j * n + m + 2 - 2 = p ^ j * n + m := by omega
    rw [h3, h2]
    omega
  obtain ⟨b, b', hne, hdelta⟩ :=
    CFunc3.exists_collision (D := D) hD p hjpos h3j hn8 hm1 hP8 hPlt
  set c : Fin m → CFunc3 D := fun i => (b i).toCFunc D - (b' i).toCFunc D with hc_def
  have hc : ∀ i, c i = (b i).toCFunc D - (b' i).toCFunc D := fun _ => rfl
  have hc_bound : ∀ i, CFunc3.poleOrder (c i) ≤ n := by
    intro i
    have h1 : CFunc3.poleOrder ((b i).toCFunc D) ≤ n :=
      Param3.poleOrder_toCFunc_le hD hn8 (b i)
    have h2 : CFunc3.poleOrder (-((b' i).toCFunc D)) ≤ n :=
      (CFunc3.poleOrder_neg _).trans_le (Param3.poleOrder_toCFunc_le hD hn8 (b' i))
    have hsub : c i = (b i).toCFunc D + (-((b' i).toCFunc D)) := by
      simp [hc_def, sub_eq_add_neg]
    rw [hsub]
    exact (CFunc3.poleOrder_add_le hD _ _).trans (max_le h1 h2)
  have hWne : CFunc3.Wof p E m c ≠ 0 := by
    have h := CFunc3.Wof_sub_ne_zero (D := D) hD h3F p hEpos h3E hn8 hn_lt hm1
      (b := b) (b'' := b') hne
    simpa [hc_def] using h
  have hvan : ∀ x y : F, y ^ 3 = D.eval x → CFunc3.eval (CFunc3.Wof p E m c) x y = 0 := by
    intro x y hy
    refine CFunc3.eval_Wof_eq_zero_of_delta_eq (D := D) p hEpos hjpos h3E h3j ?_ hc hdelta x y hy
    have hEj : E + j = 6 * k := by omega
    rw [hEj]
    exact hcard
  have hN : (Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = D.eval pt.1)).card
      ≤ CFunc3.poleOrder (CFunc3.Wof p E m c) + 4 :=
    pointCount_le (D := D) hD hWne hω h3F hvan
  have hpole : CFunc3.poleOrder (CFunc3.Wof p E m c) ≤ n + p ^ E * (m + 2) :=
    CFunc3.poleOrder_Wof_le (D := D) hD p hm1 h3E (c := c) hc_bound
  have harith : n + p ^ E * (m + 2) = p ^ (6 * k) + (3 * p + 1) * n := by
    simpa only [hn_def, hm_def, hE_def] using poleOrder_bound_arith (p := p) (k := k) hpp hk
  have hpole' : CFunc3.poleOrder (CFunc3.Wof p E m c)
      ≤ p ^ (6 * k) + (3 * p + 1) * p ^ (3 * k) := by
    calc CFunc3.poleOrder (CFunc3.Wof p E m c) ≤ n + p ^ E * (m + 2) := hpole
      _ = p ^ (6 * k) + (3 * p + 1) * n := harith
      _ = p ^ (6 * k) + (3 * p + 1) * p ^ (3 * k) := by rw [hn_def]
  have hnat : (Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = D.eval pt.1)).card
      ≤ p ^ (6 * k) + (3 * p + 1) * p ^ (3 * k) + 4 := by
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
      ≤ (p ^ (6 * k) : ℝ) + ((3 * p + 1 : ℕ) : ℝ) * (p ^ (3 * k) : ℝ) + 4 := by
        exact_mod_cast hnat
    _ = (Fintype.card F : ℝ) + (3 * p + 1) * Real.sqrt (Fintype.card F) + 4 := by
        have h1 : (Fintype.card F : ℝ) = (p : ℝ) ^ (6 * k) := by
          rw [hcard, Nat.cast_pow]
        have h2 : Real.sqrt (Fintype.card F) = (p : ℝ) ^ (3 * k) := by
          rw [hcard, Nat.cast_pow, hsqrt]
        rw [h2, h1]
        push_cast
        first | ring | exact Nat.cast_pow p (6 * k)

end FormalDerivativeRiemann
