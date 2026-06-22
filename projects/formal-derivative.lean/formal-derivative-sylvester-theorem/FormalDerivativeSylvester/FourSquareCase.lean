import FormalDerivativeSylvester.SquareDivisibilityBound
import FormalDerivativeSylvester.SameDegreeReciprocity

set_option maxHeartbeats 6400000

/-!
# 同度四素因子情形的组合矛盾

每个二次局部和的次数为 `2δ`，右侧三个素因子次数均为 `δ`，且指数至多一，
所以每行恰选两个目标。同度互除排斥禁止同一无序素因子对被双向选择；
四个顶点只有六对无序素因子，却需要八条有向边，矛盾。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

theorem no_four_row_reciprocal_system
    {b1 c1 d1 a2 c2 d2 a3 b3 d3 a4 b4 c4 : ℕ}
    (hrowP : b1 + c1 + d1 = 2)
    (hrowQ : a2 + c2 + d2 = 2)
    (hrowR : a3 + b3 + d3 = 2)
    (hrowS : a4 + b4 + c4 = 2)
    (hPQ : b1 + a2 ≤ 1) (hPR : c1 + a3 ≤ 1) (hPS : d1 + a4 ≤ 1)
    (hQR : c2 + b3 ≤ 1) (hQS : d2 + b4 ≤ 1) (hRS : d3 + c4 ≤ 1) : False := by
  omega

/-- 一对反向局部方程中，两个反向指数之和至多一。 -/
theorem pair_exponent_sum_le_one_of_local_eq
    {X Y A B : F2Poly} {u r : ℕ}
    (hX : Irreducible X) (hY : Irreducible Y)
    (hXM : X.Monic) (hYM : Y.Monic) (hXY : X ≠ Y)
    (hdeg : X.natDegree = Y.natDegree) (hu : u ≤ 1) (hr : r ≤ 1)
    (hEqX : geomSum X 2 = Y ^ u * A)
    (hEqY : geomSum Y 2 = X ^ r * B) : u + r ≤ 1 := by
  by_cases hu0 : u = 0
  · omega
  · have hupos : 0 < u := Nat.pos_of_ne_zero hu0
    have hYdiv : Y ∣ geomSum X 2 := by
      rw [hEqX]
      exact dvd_trans (dvd_pow_self Y hupos.ne') (dvd_mul_right _ _)
    have hnot := sameDegree_reciprocity hX hY hXM hYM hXY hdeg hYdiv
    have hr0 : r = 0 := by
      by_contra hrne
      have hrpos : 0 < r := Nat.pos_of_ne_zero hrne
      have hXdiv : X ∣ geomSum Y 2 := by
        rw [hEqY]
        exact dvd_trans (dvd_pow_self X hrpos.ne') (dvd_mul_right _ _)
      exact hnot hXdiv
    omega

/-- 同度二次局部方程的行和为二。 -/
theorem local_row_sum_eq_two
    {X Y Z W : F2Poly} {u v w : ℕ}
    (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hZ : Irreducible Z) (hW : Irreducible W)
    (hYdeg : X.natDegree = Y.natDegree)
    (hZdeg : X.natDegree = Z.natDegree)
    (hWdeg : X.natDegree = W.natDegree)
    (hEq : geomSum X 2 = Y ^ u * Z ^ v * W ^ w) : u + v + w = 2 := by
  have hdeg := geomSum_eq_three_pow_natDegree hX hXM hY hZ hW hEq
  have hδ : 0 < X.natDegree := natDegree_pos_of_monic_irreducible hX hXM
  rw [← hYdeg, ← hZdeg, ← hWdeg] at hdeg
  have hdeg' : 2 * X.natDegree = (u + v + w) * X.natDegree := by
    rw [Nat.add_mul, Nat.add_mul]
    exact hdeg
  exact Nat.mul_right_cancel hδ hdeg'.symm

/-- 同度四素因子的局部二次方程组不可能。 -/
theorem no_sameDegree_four_local_quadratic_system
    {P Q R S : F2Poly}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRdeg : P.natDegree = R.natDegree)
    (hPSdeg : P.natDegree = S.natDegree)
    {b1 c1 d1 a2 c2 d2 a3 b3 d3 a4 b4 c4 : ℕ}
    (hEqP : geomSum P 2 = Q ^ b1 * R ^ c1 * S ^ d1)
    (hEqQ : geomSum Q 2 = P ^ a2 * R ^ c2 * S ^ d2)
    (hEqR : geomSum R 2 = P ^ a3 * Q ^ b3 * S ^ d3)
    (hEqS : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4) : False := by
  have hQRdeg : Q.natDegree = R.natDegree := hPQdeg.symm.trans hPRdeg
  have hQSdeg : Q.natDegree = S.natDegree := hPQdeg.symm.trans hPSdeg
  have hRQdeg : R.natDegree = Q.natDegree := hPRdeg.symm.trans hPQdeg
  have hRSdeg : R.natDegree = S.natDegree := hPRdeg.symm.trans hPSdeg
  have hSQdeg : S.natDegree = Q.natDegree := hPSdeg.symm.trans hPQdeg
  have hSRdeg : S.natDegree = R.natDegree := hPSdeg.symm.trans hPRdeg
  have hrowP := local_row_sum_eq_two hP hPM hQ hR hS hPQdeg hPRdeg hPSdeg hEqP
  have hrowQ := local_row_sum_eq_two hQ hQM hP hR hS hPQdeg.symm hQRdeg hQSdeg hEqQ
  have hrowR := local_row_sum_eq_two hR hRM hP hQ hS hPRdeg.symm hRQdeg hRSdeg hEqR
  have hrowS := local_row_sum_eq_two hS hSM hP hQ hR hPSdeg.symm hSQdeg hSRdeg hEqS
  obtain ⟨hb1, hc1, hd1⟩ := exponent_le_one_of_geomSum_two_eq_three_pow_same_degree
    hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS hPQdeg hPRdeg hPSdeg hEqP
  obtain ⟨ha2, hc2, hd2⟩ := exponent_le_one_of_geomSum_two_eq_three_pow_same_degree
    hQ hQM hP hPM hR hRM hS hSM (fun h => hPQ h.symm) hQR hQS
    hPQdeg.symm hQRdeg hQSdeg hEqQ
  obtain ⟨ha3, hb3, hd3⟩ := exponent_le_one_of_geomSum_two_eq_three_pow_same_degree
    hR hRM hP hPM hQ hQM hS hSM (fun h => hPR h.symm) (fun h => hQR h.symm) hRS
    hPRdeg.symm hRQdeg hRSdeg hEqR
  obtain ⟨ha4, hb4, hc4⟩ := exponent_le_one_of_geomSum_two_eq_three_pow_same_degree
    hS hSM hP hPM hQ hQM hR hRM (fun h => hPS h.symm) (fun h => hQS h.symm)
    (fun h => hRS h.symm) hPSdeg.symm hSQdeg hSRdeg hEqS
  have hEqP' : geomSum P 2 = Q ^ b1 * (R ^ c1 * S ^ d1) := hEqP.trans (by ring)
  have hEqQ' : geomSum Q 2 = P ^ a2 * (R ^ c2 * S ^ d2) := hEqQ.trans (by ring)
  have hEqR' : geomSum R 2 = P ^ a3 * (Q ^ b3 * S ^ d3) := hEqR.trans (by ring)
  have hEqS' : geomSum S 2 = P ^ a4 * (Q ^ b4 * R ^ c4) := hEqS.trans (by ring)
  have hPQpair := pair_exponent_sum_le_one_of_local_eq
    hP hQ hPM hQM hPQ hPQdeg hb1 ha2 hEqP' hEqQ'
  have hEqP_R : geomSum P 2 = R ^ c1 * (Q ^ b1 * S ^ d1) := by
    rw [hEqP']; ring
  have hEqR_P : geomSum R 2 = P ^ a3 * (Q ^ b3 * S ^ d3) := hEqR'
  have hPRpair := pair_exponent_sum_le_one_of_local_eq
    hP hR hPM hRM hPR hPRdeg hc1 ha3 hEqP_R hEqR_P
  have hEqP_S : geomSum P 2 = S ^ d1 * (Q ^ b1 * R ^ c1) := by
    rw [hEqP']; ring
  have hEqS_P : geomSum S 2 = P ^ a4 * (Q ^ b4 * R ^ c4) := hEqS'
  have hPSpair := pair_exponent_sum_le_one_of_local_eq
    hP hS hPM hSM hPS hPSdeg hd1 ha4 hEqP_S hEqS_P
  have hEqQ_R : geomSum Q 2 = R ^ c2 * (P ^ a2 * S ^ d2) := by
    rw [hEqQ']; ring
  have hEqR_Q : geomSum R 2 = Q ^ b3 * (P ^ a3 * S ^ d3) := by
    rw [hEqR']; ring
  have hQRpair := pair_exponent_sum_le_one_of_local_eq
    hQ hR hQM hRM hQR hQRdeg hc2 hb3 hEqQ_R hEqR_Q
  have hEqQ_S : geomSum Q 2 = S ^ d2 * (P ^ a2 * R ^ c2) := by
    rw [hEqQ']; ring
  have hEqS_Q : geomSum S 2 = Q ^ b4 * (P ^ a4 * R ^ c4) := by
    rw [hEqS']; ring
  have hQSpair := pair_exponent_sum_le_one_of_local_eq
    hQ hS hQM hSM hQS hQSdeg hd2 hb4 hEqQ_S hEqS_Q
  have hEqR_S : geomSum R 2 = S ^ d3 * (P ^ a3 * Q ^ b3) := by
    rw [hEqR']; ring
  have hEqS_R : geomSum S 2 = R ^ c4 * (P ^ a4 * Q ^ b4) := by
    rw [hEqS']; ring
  have hRSpair := pair_exponent_sum_le_one_of_local_eq
    hR hS hRM hSM hRS hRSdeg hd3 hc4
    hEqR_S hEqS_R
  exact no_four_row_reciprocal_system hrowP hrowQ hrowR hrowS
    hPQpair hPRpair hPSpair hQRpair hQSpair hRSpair

end

end FormalDerivativeSylvester
