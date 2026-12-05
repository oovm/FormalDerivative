import FormalDerivativeRiemann.KummerScaleGen

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般 `m` 的显式尺度平方根界（逻辑块 S85）

在 S83–S84 的矩形族上取

`f = p^(s-r)`，`t = p^s`，`e = p^(s+r)`，`Q = p^(2s) = #F`，
`K = f/m + K₀ + 1`，`V = kummerRectV m d K`，`C = (m-1)d + mK₀`。

则 `ef=Q`、`e=p^r p^s`、`V≤f+C`，所以 S82 的点数界给出

`N ≤ t+eV+d ≤ Q+(C p^r+1)√Q+d`。

碰撞不等式与 `f,e≡1 mod m`、`m` 次单位根存在仍作为显式前提；
这些前提的纯算术/整塔验证留给后续块。因此本块本身不是整塔一致界，
也不是一般函数域 RH。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 由 `2g=(m-1)(d-1)` 得 `g≤(m-1)d`。 -/
theorem g_le_mul_pred_of_two_mul_eq {m d g : ℕ}
    (hg : 2 * g = (m - 1) * (d - 1)) : g ≤ (m - 1) * d := by
  have h : (m - 1) * (d - 1) ≤ (m - 1) * d :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

/-- `g≤V`（矩形族含全部基线次数）。 -/
theorem g_le_kummerRectV_of_two_mul_eq {m d K g : ℕ} (_hK : 0 < K)
    (hg : 2 * g = (m - 1) * (d - 1)) : g ≤ kummerRectV m d K := by
  have hgB := g_le_mul_pred_of_two_mul_eq hg
  unfold kummerRectV
  omega

/-- **显式尺度的一般 Kummer 曲线点数上界**。 -/
theorem kummerPointCount_le_sqrt_gen_r
    {m d g Ag q q' s r K₀ : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.natDegree = d) (hd1 : 1 ≤ d)
    (hco : Nat.Coprime m d) (hm : 0 < m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1))
    (hsr : r ≤ s) (hr : 1 ≤ r)
    (htdim : (m - 1) * d ≤ p ^ s)
    (hf : p ^ (s - r) = m * q' + 1)
    (he : p ^ (s + r) = m * q + 1)
    (hcard : Fintype.card F = p ^ (2 * s))
    (hcoll :
      kummerRectV m d (p ^ (s - r) / m + K₀ + 1) - g + 1
        + p ^ (s - r) * (g - 1)
      < (m * (p ^ (s - r) / m + K₀ + 1) - p ^ (s - r))
          * (p ^ s - g + 1))
    {R : Finset F} (hRcard : R.card = m) (hRroot : ∀ ζ ∈ R, ζ ^ m = 1) :
    ((kummerAffineCurvePoints m D).card : ℝ)
      ≤ (Fintype.card F : ℝ)
        + (((((m - 1) * d + m * K₀) * p ^ r + 1 : ℕ) : ℝ))
            * Real.sqrt (Fintype.card F) + d := by
  classical
  have hpp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hpp.two_le
  have hp1 : 1 < p := hpp.one_lt
  set f : ℕ := p ^ (s - r) with hf_def
  set n : ℕ := p ^ s with hn_def
  set e : ℕ := p ^ (s + r) with he_def
  set K : ℕ := f / m + K₀ + 1 with hK_def
  set V : ℕ := kummerRectV m d K with hV_def
  set C : ℕ := (m - 1) * d + m * K₀ with hC_def
  have hKpos : 0 < K := by
    rw [hK_def]
    exact Nat.succ_pos _
  have hVle : V ≤ f + C := by
    rw [hV_def, hK_def]
    simpa only [hC_def, Nat.add_assoc] using
      (kummerRectV_le_of_scale (m := m) (d := d) (f := f) (K₀ := K₀) hm)
  have hfK : f ≤ m * K := le_mul_div_add_succ (m := m) (f := f) (K₀ := K₀) hm
  have hgB : g ≤ (m - 1) * d := g_le_mul_pred_of_two_mul_eq hg
  have hgV : g ≤ V := by
    rw [hV_def]
    exact g_le_kummerRectV_of_two_mul_eq hKpos hg
  have hBV : (m - 1) * d ≤ V := by
    rw [hV_def, kummerRectV]
    exact Nat.le_add_right _ _
  have hgt : g ≤ n := hgB.trans htdim
  have htdim' : (m - 1) * d ≤ n := by simpa [hn_def] using htdim
  have hPdim : (m - 1) * d ≤ f * n + V :=
    hBV.trans (Nat.le_add_left V (f * n))
  have hn_lt_e : n < e := by
    rw [hn_def, he_def]
    exact Nat.pow_lt_pow_right hp1 (by omega)
  have hE : e = p ^ (s + r) := rfl
  have hj : f = p ^ (s - r) := rfl
  have hEj : s + r + (s - r) = 2 * s := by omega
  have hcardEJ : Fintype.card F = p ^ (s + r + (s - r)) := by
    rw [hEj]
    exact hcard
  have hD0 : D ≠ 0 := by
    intro hzero
    subst D
    simp at hD
    omega
  have hnat : (kummerAffineCurvePoints m D).card ≤ n + e * V + d := by
    apply exists_collision_rect_and_card_le
      (m := m) (d := d) (t := n) (f := f) (q' := q') (V := V)
      (P := f * n + V) (g := g) (Ag := Ag) (e := e) (q := q)
      (p := p) (E := s + r) (j := s - r)
    · exact hm
    · exact hd1
    · exact hco
    · exact htdim'
    · exact hg
    · exact hAg
    · simpa [hf_def] using hf
    · exact hD.le
    · exact hKpos
    · exact rfl
    · exact rfl
    · exact hPdim
    · apply kummerCollision_exp_of_bounds (m := m) (d := d) (t := n)
        (f := f) (V := V) (P := f * n + V) (g := g) (K := K)
        hg1 hgt hgV rfl hfK
      simpa [hV_def, hK_def, hn_def, hf_def] using hcoll
    · simpa [he_def] using he
    · exact hn_lt_e
    · exact hE
    · exact hj
    · exact hcardEJ
    · exact hD0
    · exact hD
    · exact hRcard
    · exact hRroot
  have hEf : e * f = p ^ (2 * s) := by
    rw [he_def, hf_def]
    exact pow_E_mul_pow_j_eq hsr
  have hEn : e = p ^ r * n := by
    rw [he_def, hn_def]
    exact pow_E_eq_pow_r_mul_pow_s p s r
  have hsqrt : Real.sqrt (Fintype.card F) = (p ^ s : ℝ) := by
    have harg : (Fintype.card F : ℝ) = (p ^ s : ℝ) * (p ^ s : ℝ) := by
      rw [hcard]
      norm_cast
      rw [← pow_add]
      congr 1
      omega
    rw [harg]
    exact Real.sqrt_mul_self (by positivity)
  have hcast : ((kummerAffineCurvePoints m D).card : ℝ)
      ≤ (n : ℝ) + (e : ℝ) * (V : ℝ) + d := by
    exact_mod_cast hnat
  have hVreal : (V : ℝ) ≤ (f : ℝ) + C := by exact_mod_cast hVle
  have hmain : (n : ℝ) + (e : ℝ) * (V : ℝ) + d
      ≤ (p ^ (2 * s) : ℝ) + ((C * p ^ r + 1 : ℕ) : ℝ) * (p ^ s : ℝ) + d := by
    have heReal : (e : ℝ) = (p ^ r : ℝ) * (n : ℝ) := by exact_mod_cast hEn
    have hEfReal : (e : ℝ) * (f : ℝ) = (p ^ (2 * s) : ℝ) := by
      exact_mod_cast hEf
    have hnReal : (n : ℝ) = (p ^ s : ℝ) := by exact_mod_cast rfl
    calc
      (n : ℝ) + (e : ℝ) * (V : ℝ) + d
          ≤ (n : ℝ) + (e : ℝ) * ((f : ℝ) + C) + d := by
            gcongr
      _ = (e : ℝ) * (f : ℝ) + (e : ℝ) * C + (n : ℝ) + d := by ring
      _ = (p ^ (2 * s) : ℝ) + (((C * p ^ r + 1 : ℕ) : ℝ)) * (p ^ s : ℝ) + d := by
            rw [hEfReal, heReal]
            push_cast
            rw [hnReal]
            ring
  have hcardReal : (Fintype.card F : ℝ) = (p : ℝ) ^ (2 * s) := by
    exact_mod_cast hcard
  calc
    ((kummerAffineCurvePoints m D).card : ℝ)
        ≤ (n : ℝ) + (e : ℝ) * (V : ℝ) + d := hcast
    _ ≤ (p ^ (2 * s) : ℝ) + ((C * p ^ r + 1 : ℕ) : ℝ) * (p ^ s : ℝ) + d := hmain
    _ = (Fintype.card F : ℝ)
          + ((C * p ^ r + 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) + d := by
          rw [hsqrt, ← hcardReal]

end Kummer
end FormalDerivativeRiemann
