import FormalDerivativeSylvester.CanadaySquareBound
import FormalDerivativeSylvester.FiveEqualQuadratic

set_option maxHeartbeats 12800000

/-!
# 两最小度配置在 `deg T < 2 deg P` 时的排除

设 `P,Q` 为两个最小度素位，且 `deg P < deg R ≤ deg S ≤ deg T < 2 deg P`。
每个源素数的次数都小于 `2δ`，而每个目标素数的次数至少为 `δ`。
Canaday 平方因子界因此把全部二十个右侧指数压到 `0/1`。

指数守恒与次数方程随后迫使 `a=b=c=2`、`e=d=1`，并最终得到
`σ(S²)=PQR=σ(T²)`，与不同奇素位的二次几何和不能相等矛盾。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 小次数比下，局部行中单个目标素位的指数至多一。 -/
private theorem small_ratio_exp_le_one
    {X Y C : F2Poly} {n u δ : ℕ}
    (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hYM : Y.Monic) (hXY : X ≠ Y)
    (hn : 0 < n) (hXlt : X.natDegree < 2 * δ) (hYδ : δ ≤ Y.natDegree)
    (hEq : geomSum X (2 * n) = Y ^ u * C) : u ≤ 1 := by
  by_contra hu
  have hu2 : 1 < u := by omega
  have hcan := natDegree_gt_two_of_pow_mul_eq_geomSum_two_mul
    hX hXM hY hYM hXY hn hu2 hEq
  omega

/-- 小次数比下，四素幂局部行的全部指数至多一。 -/
private theorem small_ratio_four_exp_le_one
    {X Y Z W V : F2Poly} {n u v w z δ : ℕ}
    (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hZ : Irreducible Z) (hZM : Z.Monic)
    (hW : Irreducible W) (hWM : W.Monic)
    (hV : Irreducible V) (hVM : V.Monic)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hXW : X ≠ W) (hXV : X ≠ V)
    (hn : 0 < n) (hXlt : X.natDegree < 2 * δ)
    (hYδ : δ ≤ Y.natDegree) (hZδ : δ ≤ Z.natDegree)
    (hWδ : δ ≤ W.natDegree) (hVδ : δ ≤ V.natDegree)
    (hEq : geomSum X (2 * n) = Y ^ u * Z ^ v * W ^ w * V ^ z) :
    u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ z ≤ 1 := by
  have hu := small_ratio_exp_le_one (u := u) hX hXM hY hYM hXY hn hXlt hYδ
    (C := Z ^ v * W ^ w * V ^ z) (by rw [hEq]; ring)
  have hv := small_ratio_exp_le_one (u := v) hX hXM hZ hZM hXZ hn hXlt hZδ
    (C := Y ^ u * W ^ w * V ^ z) (by rw [hEq]; ring)
  have hw := small_ratio_exp_le_one (u := w) hX hXM hW hWM hXW hn hXlt hWδ
    (C := Y ^ u * Z ^ v * V ^ z) (by rw [hEq]; ring)
  have hz := small_ratio_exp_le_one (u := z) hX hXM hV hVM hXV hn hXlt hVδ
    (C := Y ^ u * Z ^ v * W ^ w) (by rw [hEq]; ring)
  exact ⟨hu, hv, hw, hz⟩

/-- 两最小度、三大点且最大次数小于 `2δ` 的局部 Euler 系统不可能成立。 -/
theorem no_two_minimal_local_system_of_largest_lt_two_min
    {P Q R S T : F2Poly}
    {a b c d e b1 c1 d1 e1 a2 c2 d2 e2 a3 b3 d3 e3 a4 b4 c4 e4
      a5 b5 c5 d5 : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S) (hPT : P ≠ T)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hQT : Q ≠ T)
    (hRS : R ≠ S) (hRT : R ≠ T) (hST : S ≠ T)
    (_hP0 : eval 0 P = 1) (_hQ0 : eval 0 Q = 1)
    (_hR0 : eval 0 R = 1) (hS0 : eval 0 S = 1) (hT0 : eval 0 T = 1)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRlt : P.natDegree < R.natDegree)
    (hPSlt : P.natDegree < S.natDegree)
    (hPTlt : P.natDegree < T.natDegree)
    (hRSle : R.natDegree ≤ S.natDegree)
    (hSTle : S.natDegree ≤ T.natDegree)
    (hTltTwo : T.natDegree < 2 * P.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d) (he0 : 0 < e)
    (hconsP : 2 * a = a2 + a3 + a4 + a5)
    (hconsQ : 2 * b = b1 + b3 + b4 + b5)
    (hconsR : 2 * c = c1 + c2 + c4 + c5)
    (hconsS : 2 * d = d1 + d2 + d3 + d5)
    (hconsT : 2 * e = e1 + e2 + e3 + e4)
    (hEqP : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1 * T ^ e1)
    (hEqQ : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2 * T ^ e2)
    (hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3 * T ^ e3)
    (hEqS : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 * T ^ e4)
    (hEqT : geomSum T (2 * e) = P ^ a5 * Q ^ b5 * R ^ c5 * S ^ d5)
    (hdegP : 2 * a * P.natDegree =
      b1 * Q.natDegree + c1 * R.natDegree + d1 * S.natDegree + e1 * T.natDegree)
    (hdegQ : 2 * b * Q.natDegree =
      a2 * P.natDegree + c2 * R.natDegree + d2 * S.natDegree + e2 * T.natDegree)
    (hdegR : 2 * c * R.natDegree =
      a3 * P.natDegree + b3 * Q.natDegree + d3 * S.natDegree + e3 * T.natDegree)
    (hdegS : 2 * d * S.natDegree =
      a4 * P.natDegree + b4 * Q.natDegree + c4 * R.natDegree + e4 * T.natDegree)
    (hdegT : 2 * e * T.natDegree =
      a5 * P.natDegree + b5 * Q.natDegree + c5 * R.natDegree + d5 * S.natDegree) :
    False := by
  have hδ : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  have hPlt2 : P.natDegree < 2 * P.natDegree := by omega
  have hQlt2 : Q.natDegree < 2 * P.natDegree := by omega
  have hRlt2 : R.natDegree < 2 * P.natDegree := by omega
  have hSlt2 : S.natDegree < 2 * P.natDegree := by omega

  have hPb := small_ratio_four_exp_le_one
    hP hPM hQ hQM hR hRM hS hSM hT hTM hPQ hPR hPS hPT
    ha0 hPlt2 hPQdeg.le hPRlt.le hPSlt.le hPTlt.le hEqP
  have hQb := small_ratio_four_exp_le_one
    hQ hQM hP hPM hR hRM hS hSM hT hTM
    (fun h => hPQ h.symm) hQR hQS hQT
    hb0 hQlt2 (le_refl P.natDegree) hPRlt.le hPSlt.le hPTlt.le hEqQ
  have hRb := small_ratio_four_exp_le_one
    hR hRM hP hPM hQ hQM hS hSM hT hTM
    (fun h => hPR h.symm) (fun h => hQR h.symm) hRS hRT
    hc0 hRlt2 (le_refl P.natDegree) hPQdeg.le hPSlt.le hPTlt.le hEqR
  have hSb := small_ratio_four_exp_le_one
    hS hSM hP hPM hQ hQM hR hRM hT hTM
    (fun h => hPS h.symm) (fun h => hQS h.symm) (fun h => hRS h.symm) hST
    hd0 hSlt2 (le_refl P.natDegree) hPQdeg.le hPRlt.le hPTlt.le hEqS
  have hTb := small_ratio_four_exp_le_one
    hT hTM hP hPM hQ hQM hR hRM hS hSM
    (fun h => hPT h.symm) (fun h => hQT h.symm)
    (fun h => hRT h.symm) (fun h => hST h.symm)
    he0 hTltTwo (le_refl P.natDegree) hPQdeg.le hPRlt.le hPSlt.le hEqT
  have hb1le := hPb.1
  have hc1le := hPb.2.1
  have hd1le := hPb.2.2.1
  have he1le := hPb.2.2.2
  have ha2le := hQb.1
  have hc2le := hQb.2.1
  have hd2le := hQb.2.2.1
  have he2le := hQb.2.2.2
  have ha3le := hRb.1
  have hb3le := hRb.2.1
  have hd3le := hRb.2.2.1
  have he3le := hRb.2.2.2
  have ha4le := hSb.1
  have hb4le := hSb.2.1
  have hc4le := hSb.2.2.1
  have he4le := hSb.2.2.2
  have ha5le := hTb.1
  have hb5le := hTb.2.1
  have hc5le := hTb.2.2.1
  have hd5le := hTb.2.2.2

  have haUpper : a ≤ 2 := by omega
  have hbUpper : b ≤ 2 := by omega
  have hcUpper : c ≤ 2 := by omega
  have hdUpper : d ≤ 2 := by omega
  have heUpper : e ≤ 2 := by omega

  have ha2 : a = 2 := by
    rcases (by omega : a = 1 ∨ a = 2) with ha1 | ha2
    · exfalso
      have hdegP1 := hdegP
      rw [ha1] at hdegP1
      norm_num at hdegP1
      interval_cases b1 <;> interval_cases c1 <;>
        interval_cases d1 <;> interval_cases e1 <;>
        simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hdegP1 <;>
        omega
    · exact ha2

  have hb2 : b = 2 := by
    rcases (by omega : b = 1 ∨ b = 2) with hb1 | hb2
    · exfalso
      have hdegQ1 := hdegQ
      rw [hb1] at hdegQ1
      norm_num at hdegQ1
      interval_cases a2 <;> interval_cases c2 <;>
        interval_cases d2 <;> interval_cases e2 <;>
        simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hdegQ1 <;>
        omega
    · exact hb2

  have ha21 : a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1 := by
    have h := hconsP
    rw [ha2] at h
    omega
  have hb11 : b1 = 1 ∧ b3 = 1 ∧ b4 = 1 ∧ b5 = 1 := by
    have h := hconsQ
    rw [hb2] at h
    omega
  have ha31 := ha21.2.1
  have ha41 := ha21.2.2.1
  have ha51 := ha21.2.2.2
  have hb31 := hb11.2.1
  have hb41 := hb11.2.2.1
  have hb51 := hb11.2.2.2

  have hdegTmin : 2 * e * T.natDegree =
      2 * P.natDegree + c5 * R.natDegree + d5 * S.natDegree := by
    have h := hdegT
    rw [ha51, hb51] at h
    simp only [Nat.one_mul] at h
    rw [hPQdeg.symm] at h
    simpa [Nat.two_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

  have he1 : e = 1 := by
    rcases (by omega : e = 1 ∨ e = 2) with he1 | he2
    · exact he1
    · exfalso
      have hdegT2 := hdegTmin
      rw [he2] at hdegT2
      norm_num at hdegT2
      have hc5r : c5 * R.natDegree ≤ R.natDegree := by
        simpa using Nat.mul_le_mul_right R.natDegree hc5le
      have hd5s : d5 * S.natDegree ≤ S.natDegree := by
        simpa using Nat.mul_le_mul_right S.natDegree hd5le
      omega

  have hc5d5sum : c5 + d5 = 1 := by
    have h := hdegTmin
    rw [he1] at h
    norm_num at h
    interval_cases c5 <;> interval_cases d5 <;>
      simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at h <;>
      omega

  have hc2 : c = 2 := by
    rcases (by omega : c = 1 ∨ c = 2) with hc1 | hc2
    · exfalso
      have hdegR1 := hdegR
      rw [hc1, ha31, hb31] at hdegR1
      norm_num at hdegR1
      interval_cases d3 <;> interval_cases e3 <;>
        simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hdegR1 <;>
        omega
    · exact hc2

  have hc11 : c1 = 1 ∧ c2 = 1 ∧ c4 = 1 ∧ c5 = 1 := by
    have h := hconsR
    rw [hc2] at h
    omega
  have hc41 := hc11.2.2.1
  have hc51 := hc11.2.2.2
  have hd50 : d5 = 0 := by omega

  have hd1 : d = 1 := by
    rcases (by omega : d = 1 ∨ d = 2) with hd1 | hd2
    · exact hd1
    · exfalso
      have h := hconsS
      rw [hd2, hd50] at h
      omega

  have he40 : e4 = 0 := by
    rcases (by omega : e4 = 0 ∨ e4 = 1) with he40 | he41
    · exact he40
    · exfalso
      have hdegS1 := hdegS
      rw [hd1, ha41, hb41, hc41, he41] at hdegS1
      norm_num at hdegS1
      omega

  have hEqS2 : geomSum S 2 = P * Q * R := by
    have h := hEqS
    rw [hd1, ha41, hb41, hc41, he40] at h
    simpa using h

  have hEqT2 : geomSum T 2 = P * Q * R := by
    have h := hEqT
    rw [he1, ha51, hb51, hc51, hd50] at h
    simpa using h

  exact no_eq_geomSum_two_of_distinct_eval_zero_one hS0 hT0 hST
    (hEqS2.trans hEqT2.symm)

end

end FormalDerivativeSylvester
