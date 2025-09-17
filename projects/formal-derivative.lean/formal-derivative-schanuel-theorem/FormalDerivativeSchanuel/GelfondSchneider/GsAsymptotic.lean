import FormalDerivativeSchanuel.GelfondSchneider.GsUpper
import FormalDerivativeSchanuel.GelfondSchneider.GsLower
import FormalDerivativeSchanuel.SixExponentials.SixExpAsymptotic
import FormalDerivativeSchanuel.SixExponentials.SixExpStirling
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic

/-!
# Gelfond–Schneider：渐近矛盾

第六个逻辑块：把两条界化为对数形式并取参数 \(D=k^{2},K=k,R=k^{3}\)。

* `gs_log_upper`：\(\log|\delta|\leqslant T\log|\log a|-\log T!+\log N!+
  \sum j\,\log C_\mu+T\log A+A|\log a|\)；
* `gs_log_upper_cube`：负主项 \(-\frac14 k^{8}\log k+C_8 k^{8}\)；
* `gs_no_two_sided_bound`：与 \(-C_1 k^{8}\) 型下界不相容。
-/

namespace FormalDerivativeSchanuel
namespace GelfondSchneider

open Finset SixExponentials

set_option maxHeartbeats 4000000

/-- \(D\geqslant1\) 时 \(C_\mu\geqslant1\)。 -/
theorem gsCmu_ge_one {b : ℝ} {D : ℕ} (hD : 1 ≤ D) : (1 : ℝ) ≤ gsCmu b D := by
  unfold gsCmu
  have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  nlinarith [abs_nonneg b]

/-- \(D,K,R\geqslant1\) 时 \(A\geqslant1\)。 -/
theorem gsA_ge_one {b : ℝ} {D K R : ℕ} (hD : 1 ≤ D) (hK : 1 ≤ K) (hR : 1 ≤ R) :
    (1 : ℝ) ≤ gsA b D K R := by
  unfold gsA
  have hk : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hr : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hC : (1 : ℝ) ≤ gsCmu b D := gsCmu_ge_one hD
  have h1 : (1 : ℝ) ≤ (K : ℝ) * (R : ℝ) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (K : ℝ) * (R : ℝ) := mul_le_mul hk hr zero_le_one (by linarith)
  have h2 : (1 : ℝ) ≤ (K : ℝ) * (R : ℝ) * gsCmu b D := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((K : ℝ) * (R : ℝ)) * gsCmu b D :=
          mul_le_mul h1 hC zero_le_one (by linarith)
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ ((K : ℝ) * (R : ℝ) * gsCmu b D) * (K : ℝ) :=
        mul_le_mul h2 hk zero_le_one (by linarith)

/-- **对数上界（原始形式）**。 -/
theorem gs_log_upper {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) (hbi : Irrational b)
    (D K R : ℕ) (hD : 1 ≤ D) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (e : Fin (K * R) ≃ Fin D × Fin D) :
    Real.log |gsDelta a b D K R e| ≤
      (gsT K R : ℝ) * Real.log |Real.log a| -
        Real.log (Nat.factorial (gsT K R) : ℝ) +
        Real.log (Nat.factorial (K * R) : ℝ) +
        ((∑ i : Fin (K * R), (finProdEquiv K R i).2.val) : ℝ) * Real.log (gsCmu b D) +
        (gsT K R : ℝ) * Real.log (gsA b D K R) +
        gsA b D K R * |Real.log a| := by
  classical
  have hδ : gsDelta a b D K R e ≠ 0 := gsDelta_ne_zero ha0 ha1 hbi D K R e
  have hlx : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha0 ha1
  have h1 : |gsDelta a b D K R e| ≤
      |Real.log a| ^ (gsT K R) / (Nat.factorial (gsT K R) : ℝ) * gsM a b D K R :=
    gsDelta_abs_le ha0 D K R e
  have hc1 : (0 : ℝ) < |Real.log a| ^ (gsT K R) := pow_pos (abs_pos.mpr hlx) _
  have hc2 : (0 : ℝ) < (Nat.factorial (gsT K R) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hp2 : (0 : ℝ) < gsCmu b D := lt_of_lt_of_le zero_lt_one (gsCmu_ge_one hD)
  have hp3 : (0 : ℝ) < gsA b D K R := lt_of_lt_of_le zero_lt_one (gsA_ge_one hD hK hR)
  have hp4 : (0 : ℝ) < Real.exp (gsA b D K R * |Real.log a|) := Real.exp_pos _
  have hc3 : (0 : ℝ) < gsM a b D K R := by
    unfold gsM
    refine mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_
    · exact_mod_cast Nat.factorial_pos _
    · exact pow_pos hp2 _
    · exact pow_pos hp3 _
    · exact hp4
  have hlogM : Real.log (gsM a b D K R) =
      Real.log (Nat.factorial (K * R) : ℝ) +
        ((∑ i : Fin (K * R), (finProdEquiv K R i).2.val) : ℝ) * Real.log (gsCmu b D) +
        (gsT K R : ℝ) * Real.log (gsA b D K R) +
        gsA b D K R * |Real.log a| := by
    unfold gsM
    rw [Real.log_mul (ne_of_gt (mul_pos (mul_pos (by
          exact_mod_cast Nat.factorial_pos _) (pow_pos hp2 _)) (pow_pos hp3 _))) (ne_of_gt hp4),
      Real.log_mul (ne_of_gt (mul_pos (by
          exact_mod_cast Nat.factorial_pos _) (pow_pos hp2 _))) (ne_of_gt (pow_pos hp3 _)),
      Real.log_mul (ne_of_gt (by exact_mod_cast Nat.factorial_pos _)) (ne_of_gt (pow_pos hp2 _)),
      Real.log_pow, Real.log_pow, Real.log_exp]
    rw [show ((K * (R * (R - 1) / 2) : ℕ) : ℝ) =
          ((∑ i : Fin (K * R), (finProdEquiv K R i).2.val) : ℝ) from
            by exact_mod_cast (sum_jval K R).symm]
  calc Real.log |gsDelta a b D K R e|
      ≤ Real.log (|Real.log a| ^ (gsT K R) / (Nat.factorial (gsT K R) : ℝ) *
          gsM a b D K R) :=
        Real.log_le_log (abs_pos.mpr hδ) h1
    _ = Real.log (|Real.log a| ^ (gsT K R) / (Nat.factorial (gsT K R) : ℝ)) +
          Real.log (gsM a b D K R) := by
        rw [Real.log_mul (ne_of_gt (div_pos hc1 hc2)) (ne_of_gt hc3)]
    _ = Real.log (|Real.log a| ^ (gsT K R)) -
          Real.log (Nat.factorial (gsT K R) : ℝ) +
          Real.log (gsM a b D K R) := by
        rw [Real.log_div (ne_of_gt hc1) (ne_of_gt hc2)]
    _ = (gsT K R : ℝ) * Real.log |Real.log a| -
          Real.log (Nat.factorial (gsT K R) : ℝ) +
          Real.log (gsM a b D K R) := by
        rw [Real.log_pow]
    _ = _ := by rw [hlogM]; ring

/-- 立方参数下的消失阶主项：\(T=\frac{k^{7}(k-1)}{2}\)。 -/
theorem gsT_cube (k : ℕ) :
    (gsT k (k ^ 3) : ℝ) = (k : ℝ) ^ 7 * ((k : ℝ) - 1) / 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [gsT]
  unfold gsT
  have h2 : 2 ∣ k * k ^ 3 * k ^ 3 * (k - 1) := by
    have : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
    have h : k * k ^ 3 * k ^ 3 * (k - 1) = k * (k - 1) * (k ^ 3 * k ^ 3) := by ring
    rw [h]
    exact this.mul_right _
  rw [Nat.cast_div h2 (by norm_num)]
  push_cast
  rw [show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 from Nat.cast_sub (by omega : 1 ≤ k)]
  ring

/-- \(k\geqslant2\) 时 \(\frac14 k^{8}\leqslant T\leqslant k^{8}\)。 -/
theorem gsT_cube_bounds {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 8 / 4 ≤ (gsT k (k ^ 3) : ℝ) ∧ (gsT k (k ^ 3) : ℝ) ≤ (k : ℝ) ^ 8 := by
  rw [gsT_cube]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h7 : (0 : ℝ) < (k : ℝ) ^ 7 := pow_pos (by linarith) 7
  constructor
  · have h : (k : ℝ) - 1 ≥ (k : ℝ) / 2 := by linarith
    nlinarith
  · nlinarith

/-- 立方参数下的 \(C_\mu\) 与 \(A\)。 -/
theorem gsCmu_cube (b : ℝ) (k : ℕ) :
    gsCmu b (k ^ 2) = (k : ℝ) ^ 2 * (1 + |b|) := by
  unfold gsCmu
  push_cast
  ring

theorem gsA_cube (b : ℝ) (k : ℕ) :
    gsA b (k ^ 2) k (k ^ 3) = (k : ℝ) ^ 7 * (1 + |b|) := by
  unfold gsA
  rw [gsCmu_cube]
  push_cast
  ring

/-- 立方参数下的列阶和：\(\sum j\leqslant k^{7}\)。 -/
theorem sum_jval_cube {k : ℕ} (_hk : 1 ≤ k) :
    ((∑ i : Fin (k * k ^ 3), (finProdEquiv k (k ^ 3) i).2.val) : ℝ) ≤ (k : ℝ) ^ 7 := by
  have h1 : (∑ i : Fin (k * k ^ 3), (finProdEquiv k (k ^ 3) i).2.val) =
      k * (k ^ 3 * (k ^ 3 - 1) / 2) := sum_jval k (k ^ 3)
  have h2 : k ^ 3 * (k ^ 3 - 1) / 2 ≤ k ^ 6 := by
    refine Nat.div_le_iff_le_mul_add_pred (by norm_num : 0 < 2) |>.mpr ?_
    have h : k ^ 3 * (k ^ 3 - 1) ≤ k ^ 3 * k ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pred_le _)
    have h6 : k ^ 3 * k ^ 3 = k ^ 6 := by ring
    nlinarith
  have h3 : k * (k ^ 3 * (k ^ 3 - 1) / 2) ≤ k ^ 7 := by
    calc k * (k ^ 3 * (k ^ 3 - 1) / 2) ≤ k * k ^ 6 := Nat.mul_le_mul_left _ h2
      _ = k ^ 7 := by ring
  have h4 : (∑ i : Fin (k * k ^ 3), (finProdEquiv k (k ^ 3) i).2.val) ≤ k ^ 7 :=
    h1.trans_le h3
  exact_mod_cast h4

/-- 上界常数 \(C_8(a,b)\)。 -/
noncomputable def gsC8 (a b : ℝ) : ℝ :=
  |Real.log (4 * |Real.log a| * (1 + |b|))| + 1 + 4 + (2 + |b|) +
    (1 + |b|) * |Real.log a|

/-- 立方参数上界：\(\log|\delta|\leqslant-\frac14 k^{8}\log k+C_8 k^{8}\)。 -/
theorem gs_log_upper_cube {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) (hbi : Irrational b)
    (k : ℕ) (hk : 2 ≤ k) (e : Fin (k * k ^ 3) ≃ Fin (k ^ 2) × Fin (k ^ 2)) :
    Real.log |gsDelta a b (k ^ 2) k (k ^ 3) e| ≤
      -(1 / 4) * (k : ℝ) ^ 8 * Real.log (k : ℝ) +
        gsC8 a b * (k : ℝ) ^ 8 := by
  classical
  have hkℝ : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hkl : Real.log (k : ℝ) ≤ (k : ℝ) :=
    (Real.log_le_sub_one_of_pos hk0).trans (by linarith)
  have hlg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
  have hT := gsT_cube_bounds hk
  have hA := gsA_cube b k
  have hC := gsCmu_cube b k
  have hs := sum_jval_cube (by omega : 1 ≤ k)
  have hlk : 0 < |Real.log a| := abs_pos.mpr
    (Real.log_ne_zero_of_pos_of_ne_one ha0 ha1)
  have hk2 : (1 : ℕ) ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
  have hk3 : (1 : ℕ) ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
  have hup := gs_log_upper ha0 ha1 hbi (k ^ 2) k (k ^ 3) hk2 (by omega) hk3 e
  have hT0 : (0 : ℝ) < (gsT k (k ^ 3) : ℝ) := by
    have h8 : (0 : ℝ) < (k : ℝ) ^ 8 / 4 :=
      div_pos (pow_pos hk0 8) (by norm_num)
    have := hT.1
    linarith
  have hstir : (gsT k (k ^ 3) : ℝ) * Real.log (gsT k (k ^ 3) : ℝ) -
      (gsT k (k ^ 3) : ℝ) ≤ Real.log (Nat.factorial (gsT k (k ^ 3)) : ℝ) := by
    have hne : gsT k (k ^ 3) ≠ 0 := by
      intro h
      rw [h] at hT0
      norm_num at hT0
    exact log_factorial_ge (k := gsT k (k ^ 3)) hne
  have hnl : Real.log (Nat.factorial (k * k ^ 3) : ℝ) ≤ 4 * (k : ℝ) ^ 8 := by
    have hle : Real.log (Nat.factorial (k * k ^ 3) : ℝ) ≤
        ((k * k ^ 3 : ℕ) : ℝ) * Real.log ((k * k ^ 3 : ℕ) : ℝ) :=
      log_factorial_le (Nat.succ_le_of_lt
        (Nat.mul_pos (by omega : 0 < k) (pow_pos (by omega : 0 < k) 3)))
    have h1 : ((k * k ^ 3 : ℕ) : ℝ) = (k : ℝ) ^ 4 := by push_cast; ring
    have h2 : Real.log ((k : ℝ) ^ 4) = 4 * Real.log (k : ℝ) := Real.log_pow (k : ℝ) 4
    rw [h1, h2] at hle
    have h4 : (0 : ℝ) ≤ (k : ℝ) ^ 4 := pow_nonneg (by linarith) 4
    have h5 : Real.log (k : ℝ) ≤ (k : ℝ) ^ 4 :=
      hkl.trans (by nlinarith [pow_pos hk0 4, pow_pos hk0 3])
    nlinarith [hlg, pow_pos hk0 4]
  have hpos : (0 : ℝ) < |Real.log a| * gsA b (k ^ 2) k (k ^ 3) / (gsT k (k ^ 3) : ℝ) := by
    refine div_pos (mul_pos hlk ?_) hT0
    · have : (1 : ℝ) ≤ gsA b (k ^ 2) k (k ^ 3) :=
        gsA_ge_one (Nat.one_le_pow 2 k (by omega)) (by omega : 1 ≤ k)
          (Nat.one_le_pow 3 k (by omega))
      linarith
  have hc : (0 : ℝ) ≤ |Real.log a| * (1 + |b|) := by positivity
  have hratio : |Real.log a| * gsA b (k ^ 2) k (k ^ 3) / (gsT k (k ^ 3) : ℝ) ≤
      4 * |Real.log a| * (1 + |b|) / (k : ℝ) := by
    rw [hA, gsT_cube k]
    have h1 : |Real.log a| * ((k : ℝ) ^ 7 * (1 + |b|)) /
        ((k : ℝ) ^ 7 * ((k : ℝ) - 1) / 2) =
        2 * (|Real.log a| * (1 + |b|)) / ((k : ℝ) - 1) := by
      field_simp
    rw [h1]
    refine (div_le_div_iff₀ (by linarith) (by linarith)).mpr ?_
    nlinarith
  have hmain : (gsT k (k ^ 3) : ℝ) *
      Real.log (|Real.log a| * gsA b (k ^ 2) k (k ^ 3) / (gsT k (k ^ 3) : ℝ)) ≤
      -(gsT k (k ^ 3) : ℝ) * Real.log (k : ℝ) +
        (gsT k (k ^ 3) : ℝ) * |Real.log (4 * |Real.log a| * (1 + |b|))| := by
    have hlog : Real.log (|Real.log a| * gsA b (k ^ 2) k (k ^ 3) / (gsT k (k ^ 3) : ℝ)) ≤
        Real.log (4 * |Real.log a| * (1 + |b|) / (k : ℝ)) :=
      Real.log_le_log hpos hratio
    have hsplit : Real.log (4 * |Real.log a| * (1 + |b|) / (k : ℝ)) =
        Real.log (4 * |Real.log a| * (1 + |b|)) - Real.log (k : ℝ) :=
      Real.log_div (by positivity) (by positivity)
    have hTpos : (0 : ℝ) ≤ (gsT k (k ^ 3) : ℝ) := by
      have := hT.1
      positivity
    have hle : Real.log (4 * |Real.log a| * (1 + |b|)) ≤
        |Real.log (4 * |Real.log a| * (1 + |b|))| := le_abs_self _
    calc (gsT k (k ^ 3) : ℝ) *
          Real.log (|Real.log a| * gsA b (k ^ 2) k (k ^ 3) / (gsT k (k ^ 3) : ℝ))
        ≤ (gsT k (k ^ 3) : ℝ) * Real.log (4 * |Real.log a| * (1 + |b|) / (k : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hlog hTpos
      _ = (gsT k (k ^ 3) : ℝ) *
            (Real.log (4 * |Real.log a| * (1 + |b|)) - Real.log (k : ℝ)) := by rw [hsplit]
      _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_left hle hTpos]
  have h1 : (gsT k (k ^ 3) : ℝ) * Real.log |Real.log a| -
      Real.log (Nat.factorial (gsT k (k ^ 3)) : ℝ) +
      (gsT k (k ^ 3) : ℝ) * Real.log (gsA b (k ^ 2) k (k ^ 3)) ≤
      (gsT k (k ^ 3) : ℝ) *
        Real.log (|Real.log a| * gsA b (k ^ 2) k (k ^ 3) / (gsT k (k ^ 3) : ℝ)) +
        (gsT k (k ^ 3) : ℝ) := by
    have hApos : (0 : ℝ) < gsA b (k ^ 2) k (k ^ 3) := lt_of_lt_of_le zero_lt_one
      (gsA_ge_one (Nat.one_le_pow 2 k (by omega)) (by omega : 1 ≤ k)
        (Nat.one_le_pow 3 k (by omega)))
    have hlgA : Real.log (|Real.log a| * gsA b (k ^ 2) k (k ^ 3)) =
        Real.log |Real.log a| + Real.log (gsA b (k ^ 2) k (k ^ 3)) :=
      Real.log_mul (ne_of_gt hlk) (ne_of_gt hApos)
    have hTpos : (0 : ℝ) < (gsT k (k ^ 3) : ℝ) := by
      have := hT.1
      positivity
    have hdiv : Real.log (|Real.log a| * gsA b (k ^ 2) k (k ^ 3) / (gsT k (k ^ 3) : ℝ)) =
        Real.log (|Real.log a| * gsA b (k ^ 2) k (k ^ 3)) -
          Real.log (gsT k (k ^ 3) : ℝ) :=
      Real.log_div (by positivity) (ne_of_gt hTpos)
    nlinarith
  have h2 : ((∑ i : Fin (k * k ^ 3), (finProdEquiv k (k ^ 3) i).2.val) : ℝ) *
      Real.log (gsCmu b (k ^ 2)) ≤ (2 + |b|) * (k : ℝ) ^ 8 := by
    have hlogC : Real.log (gsCmu b (k ^ 2)) ≤ 2 * Real.log (k : ℝ) + |b| := by
      rw [hC]
      have h3 : Real.log (1 + |b|) ≤ |b| := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + |b|)
        linarith
      have h2 : Real.log ((k : ℝ) ^ 2 * (1 + |b|)) ≤
          Real.log ((k : ℝ) ^ 2) + |b| := by
        rw [Real.log_mul (by positivity) (by positivity)]
        linarith
      have h4 : Real.log ((k : ℝ) ^ 2) = 2 * Real.log (k : ℝ) :=
        Real.log_pow (k : ℝ) 2
      linarith
    calc ((∑ i : Fin (k * k ^ 3), (finProdEquiv k (k ^ 3) i).2.val) : ℝ) *
          Real.log (gsCmu b (k ^ 2))
        ≤ (k : ℝ) ^ 7 * (2 * Real.log (k : ℝ) + |b|) := by
            refine mul_le_mul hs hlogC ?_ ?_
            · exact Real.log_nonneg
                (gsCmu_ge_one (Nat.one_le_pow 2 k (by omega)))
            · exact pow_nonneg (by linarith) 7
      _ ≤ (2 + |b|) * (k : ℝ) ^ 8 := by
          have hk78 : (k : ℝ) ^ 7 ≤ (k : ℝ) ^ 8 := by
            calc (k : ℝ) ^ 7 = (k : ℝ) ^ 7 * 1 := by ring
              _ ≤ (k : ℝ) ^ 7 * (k : ℝ) :=
                  mul_le_mul_of_nonneg_left hk1 (pow_nonneg (by linarith) 7)
              _ = (k : ℝ) ^ 8 := by ring
          have h : (k : ℝ) ^ 7 * (2 * Real.log (k : ℝ) + |b|) ≤
              (k : ℝ) ^ 7 * (2 * (k : ℝ) + |b|) := by
            gcongr
          have h8 : (0 : ℝ) ≤ (k : ℝ) ^ 8 := pow_nonneg (by linarith : (0 : ℝ) ≤ k) 8
          have h9 : (k : ℝ) ^ 7 * (2 * (k : ℝ) + |b|) ≤
              (2 + |b|) * (k : ℝ) ^ 8 := by
            nlinarith [hk78, abs_nonneg b, h8]
          nlinarith [h, h9]
  have h3 : gsA b (k ^ 2) k (k ^ 3) * |Real.log a| ≤
      (1 + |b|) * |Real.log a| * (k : ℝ) ^ 8 := by
    rw [hA]
    have hk78 : (k : ℝ) ^ 7 ≤ (k : ℝ) ^ 8 := by
      calc (k : ℝ) ^ 7 = (k : ℝ) ^ 7 * 1 := by ring
        _ ≤ (k : ℝ) ^ 7 * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hk1 (pow_nonneg (by linarith) 7)
        _ = (k : ℝ) ^ 8 := by ring
    have h1 : (k : ℝ) ^ 7 * (1 + |b|) ≤ (k : ℝ) ^ 8 * (1 + |b|) :=
      mul_le_mul_of_nonneg_right hk78 (by positivity)
    have h2 : (k : ℝ) ^ 7 * (1 + |b|) * |Real.log a| ≤
        (k : ℝ) ^ 8 * (1 + |b|) * |Real.log a| :=
      mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    calc (k : ℝ) ^ 7 * (1 + |b|) * |Real.log a|
        ≤ (k : ℝ) ^ 8 * (1 + |b|) * |Real.log a| := h2
      _ = (1 + |b|) * |Real.log a| * (k : ℝ) ^ 8 := by ring
  have h5 : (gsT k (k ^ 3) : ℝ) ≤ (k : ℝ) ^ 8 := hT.2
  have hmul : (k : ℝ) ^ 8 / 4 * Real.log (k : ℝ) ≤
      (gsT k (k ^ 3) : ℝ) * Real.log (k : ℝ) :=
    mul_le_mul_of_nonneg_right hT.1 hlg
  have h6 : -(gsT k (k ^ 3) : ℝ) * Real.log (k : ℝ) ≤
      -(1 / 4) * (k : ℝ) ^ 8 * Real.log (k : ℝ) := by
    have hr : (1 / 4 : ℝ) * (k : ℝ) ^ 8 = (k : ℝ) ^ 8 / 4 := by ring
    nlinarith [hmul, hr]
  have h7 : (gsT k (k ^ 3) : ℝ) * |Real.log (4 * |Real.log a| * (1 + |b|))| ≤
      |Real.log (4 * |Real.log a| * (1 + |b|))| * (k : ℝ) ^ 8 := by
    have h : (gsT k (k ^ 3) : ℝ) * |Real.log (4 * |Real.log a| * (1 + |b|))| ≤
        (k : ℝ) ^ 8 * |Real.log (4 * |Real.log a| * (1 + |b|))| :=
      mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
    nlinarith
  have h8 : (gsT k (k ^ 3) : ℝ) ≤ 1 * (k : ℝ) ^ 8 := by nlinarith
  unfold gsC8 at *
  nlinarith

/-- **渐近不相容**：\(-C_1 k^{8}\) 下界与 \(-\frac14 k^{8}\log k+C_2 k^{8}\) 上界不能同时成立。 -/
theorem gs_no_two_sided_bound {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ z : ℝ,
      -(C₁ * (k : ℝ) ^ 8) ≤ z →
      z ≤ -(1 / 4) * (k : ℝ) ^ 8 * Real.log (k : ℝ) + C₂ * (k : ℝ) ^ 8 → False := by
  obtain ⟨K, hK2, hK⟩ := exists_log_gt (B := 4 * C₁ + 4 * C₂ + 4)
  refine ⟨K, fun k hk z h1 h2 => ?_⟩
  have hlog : 4 * C₁ + 4 * C₂ + 4 < Real.log (k : ℝ) := hK k hk
  have hk8 : (0 : ℝ) < (k : ℝ) ^ 8 := by
    have hk0 : (2 : ℝ) ≤ (k : ℝ) := by
      have : (2 : ℕ) ≤ K := hK2
      exact_mod_cast (le_trans this hk)
    exact pow_pos (by linarith) 8
  nlinarith

end GelfondSchneider
end FormalDerivativeSchanuel
