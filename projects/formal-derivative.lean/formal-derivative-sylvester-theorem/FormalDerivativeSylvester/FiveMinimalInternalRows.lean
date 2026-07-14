import FormalDerivativeSylvester.FiveExponentBounds

set_option maxHeartbeats 12800000

/-!
# 四个最小度素位的内部子系统

在五个支撑点、四个最小度点的配置中，若四个最小行都不使用唯一的大次数点，
则次数方程迫使每个原指数为 `1`，且每行恰有两个值为 `1` 的内部指数。
四个行共给出八个有向整除关系，而六个无序素数对至多容纳六个单向关系，
故必有一对同度素数互相整除对方的二次几何和，违反
`sameDegree_reciprocity`。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 三个不超过一的指数之和为二时，原半指数为一。 -/
private theorem half_exponent_eq_one_of_three_binary
    {a u v w : ℕ} (ha0 : 0 < a)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hw1 : w ≤ 1)
    (h : 2 * a = u + v + w) : a = 1 ∧ u + v + w = 2 := by
  have ha1 : a = 1 := by omega
  exact ⟨ha1, by omega⟩

/-- 八个内部命中必产生一对双向命中。 -/
private theorem exists_mutual_pair_of_four_binary_rows
    {b1 c1 d1 a2 c2 d2 a3 b3 d3 a4 b4 c4 : ℕ}
    (hb1 : b1 ≤ 1) (hc1 : c1 ≤ 1) (hd1 : d1 ≤ 1)
    (ha2 : a2 ≤ 1) (hc2 : c2 ≤ 1) (hd2 : d2 ≤ 1)
    (ha3 : a3 ≤ 1) (hb3 : b3 ≤ 1) (hd3 : d3 ≤ 1)
    (ha4 : a4 ≤ 1) (hb4 : b4 ≤ 1) (hc4 : c4 ≤ 1)
    (hsumP : b1 + c1 + d1 = 2)
    (hsumQ : a2 + c2 + d2 = 2)
    (hsumR : a3 + b3 + d3 = 2)
    (hsumS : a4 + b4 + c4 = 2) :
    (a2 = 1 ∧ b1 = 1) ∨
    (a3 = 1 ∧ c1 = 1) ∨
    (a4 = 1 ∧ d1 = 1) ∨
    (b3 = 1 ∧ c2 = 1) ∨
    (b4 = 1 ∧ d2 = 1) ∨
    (c4 = 1 ∧ d3 = 1) := by
  by_contra hno
  push_neg at hno
  omega

/-- 第一个目标素数在四素幂乘积中指数为一时整除该乘积。 -/
private theorem dvd_first_four_pow_of_exp_one
    {Y Z W V : F2Poly} {u v w z : ℕ} (hu : u = 1) :
    Y ∣ Y ^ u * Z ^ v * W ^ w * V ^ z := by
  refine ⟨Z ^ v * W ^ w * V ^ z, ?_⟩
  rw [hu, pow_one]
  ring

/-- 第二个目标素数在四素幂乘积中指数为一时整除该乘积。 -/
private theorem dvd_second_four_pow_of_exp_one
    {Y Z W V : F2Poly} {u v w z : ℕ} (hv : v = 1) :
    Z ∣ Y ^ u * Z ^ v * W ^ w * V ^ z := by
  refine ⟨Y ^ u * W ^ w * V ^ z, ?_⟩
  rw [hv, pow_one]
  ring

/-- 第三个目标素数在四素幂乘积中指数为一时整除该乘积。 -/
private theorem dvd_third_four_pow_of_exp_one
    {Y Z W V : F2Poly} {u v w z : ℕ} (hw : w = 1) :
    W ∣ Y ^ u * Z ^ v * W ^ w * V ^ z := by
  refine ⟨Y ^ u * Z ^ v * V ^ z, ?_⟩
  rw [hw, pow_one]
  ring

/-- 四个最小行均不使用大次数点时的矛盾。 -/
theorem no_four_minimal_internal_local_rows
    {P Q R S T : F2Poly}
    {a b c d b1 c1 d1 e1 a2 c2 d2 e2 a3 b3 d3 e3 a4 b4 c4 e4 : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S) (hPT : P ≠ T)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hQT : Q ≠ T)
    (hRS : R ≠ S) (hRT : R ≠ T) (hST : S ≠ T)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRdeg : P.natDegree = R.natDegree)
    (hPSdeg : P.natDegree = S.natDegree)
    (hPTlt : P.natDegree < T.natDegree)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d)
    (he1 : e1 = 0) (he2 : e2 = 0) (he3 : e3 = 0) (he4 : e4 = 0)
    (hEqP : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1 * T ^ e1)
    (hEqQ : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2 * T ^ e2)
    (hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3 * T ^ e3)
    (hEqS : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 * T ^ e4)
    (hdegP : 2 * a * P.natDegree =
      b1 * Q.natDegree + c1 * R.natDegree + d1 * S.natDegree + e1 * T.natDegree)
    (hdegQ : 2 * b * Q.natDegree =
      a2 * P.natDegree + c2 * R.natDegree + d2 * S.natDegree + e2 * T.natDegree)
    (hdegR : 2 * c * R.natDegree =
      a3 * P.natDegree + b3 * Q.natDegree + d3 * S.natDegree + e3 * T.natDegree)
    (hdegS : 2 * d * S.natDegree =
      a4 * P.natDegree + b4 * Q.natDegree + c4 * R.natDegree + e4 * T.natDegree) :
    False := by
  have hδ : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  have hQleP : Q.natDegree ≤ P.natDegree := hPQdeg.symm.le
  have hRleP : R.natDegree ≤ P.natDegree := hPRdeg.symm.le
  have hSleP : S.natDegree ≤ P.natDegree := hPSdeg.symm.le
  have hPbound := exponent_le_one_of_geomSum_eq_four_pow_degree_le
    hP hPM hQ hQM hR hRM hS hSM hT hTM hPQ hPR hPS hPT
    hPQdeg.le hPRdeg.le hPSdeg.le hPTlt.le ha0 hEqP
  have hQbound := exponent_le_one_of_geomSum_eq_four_pow_degree_le
    hQ hQM hP hPM hR hRM hS hSM hT hTM
    (fun h => hPQ h.symm) hQR hQS hQT
    hPQdeg.symm.le (by omega) (by omega) (by omega) hb0 hEqQ
  have hRbound := exponent_le_one_of_geomSum_eq_four_pow_degree_le
    hR hRM hP hPM hQ hQM hS hSM hT hTM
    (fun h => hPR h.symm) (fun h => hQR h.symm) hRS hRT
    hPRdeg.symm.le (by omega) (by omega) (by omega) hc0 hEqR
  have hSbound := exponent_le_one_of_geomSum_eq_four_pow_degree_le
    hS hSM hP hPM hQ hQM hR hRM hT hTM
    (fun h => hPS h.symm) (fun h => hQS h.symm) (fun h => hRS h.symm) hST
    hPSdeg.symm.le (by omega) (by omega) (by omega) hd0 hEqS
  rw [he1] at hdegP
  rw [he2] at hdegQ
  rw [he3] at hdegR
  rw [he4] at hdegS
  simp only [Nat.zero_mul, add_zero] at hdegP hdegQ hdegR hdegS
  rw [← hPQdeg, ← hPRdeg, ← hPSdeg] at hdegP
  rw [← hPQdeg, ← hPRdeg, ← hPSdeg] at hdegQ
  rw [← hPQdeg, ← hPRdeg, ← hPSdeg] at hdegR
  rw [← hPQdeg, ← hPRdeg, ← hPSdeg] at hdegS
  rw [← Nat.add_mul, ← Nat.add_mul] at hdegP hdegQ hdegR hdegS
  have hsumP : 2 * a = (b1 + c1 + d1) := Nat.mul_right_cancel hδ hdegP
  have hsumQ : 2 * b = (a2 + c2 + d2) := Nat.mul_right_cancel hδ hdegQ
  have hsumR : 2 * c = (a3 + b3 + d3) := Nat.mul_right_cancel hδ hdegR
  have hsumS : 2 * d = (a4 + b4 + c4) := Nat.mul_right_cancel hδ hdegS
  obtain ⟨ha1, hkP⟩ := half_exponent_eq_one_of_three_binary
    ha0 hPbound.1 hPbound.2.1 hPbound.2.2.1 hsumP
  obtain ⟨hb1, hkQ⟩ := half_exponent_eq_one_of_three_binary
    hb0 hQbound.1 hQbound.2.1 hQbound.2.2.1 hsumQ
  obtain ⟨hc1, hkR⟩ := half_exponent_eq_one_of_three_binary
    hc0 hRbound.1 hRbound.2.1 hRbound.2.2.1 hsumR
  obtain ⟨hd1, hkS⟩ := half_exponent_eq_one_of_three_binary
    hd0 hSbound.1 hSbound.2.1 hSbound.2.2.1 hsumS
  have hEqP2 : geomSum P 2 = Q ^ b1 * R ^ c1 * S ^ d1 * T ^ e1 := by
    simpa [ha1] using hEqP
  have hEqQ2 : geomSum Q 2 = P ^ a2 * R ^ c2 * S ^ d2 * T ^ e2 := by
    simpa [hb1] using hEqQ
  have hEqR2 : geomSum R 2 = P ^ a3 * Q ^ b3 * S ^ d3 * T ^ e3 := by
    simpa [hc1] using hEqR
  have hEqS2 : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4 * T ^ e4 := by
    simpa [hd1] using hEqS
  have hpair := exists_mutual_pair_of_four_binary_rows
    hPbound.1 hPbound.2.1 hPbound.2.2.1
    hQbound.1 hQbound.2.1 hQbound.2.2.1
    hRbound.1 hRbound.2.1 hRbound.2.2.1
    hSbound.1 hSbound.2.1 hSbound.2.2.1
    hkP hkQ hkR hkS
  rcases hpair with hPQmut | hPRmut | hPSmut | hQRmut | hQSmut | hRSmut
  · obtain ⟨ha21, hb11⟩ := hPQmut
    have hQdvd : Q ∣ geomSum P 2 := by
      rw [hEqP2]
      exact dvd_first_four_pow_of_exp_one hb11
    have hPdvd : P ∣ geomSum Q 2 := by
      rw [hEqQ2]
      exact dvd_first_four_pow_of_exp_one ha21
    exact sameDegree_reciprocity hP hQ hPM hQM hPQ hPQdeg hQdvd hPdvd
  · obtain ⟨ha31, hc11⟩ := hPRmut
    have hRdvd : R ∣ geomSum P 2 := by
      rw [hEqP2]
      exact dvd_second_four_pow_of_exp_one hc11
    have hPdvd : P ∣ geomSum R 2 := by
      rw [hEqR2]
      exact dvd_first_four_pow_of_exp_one ha31
    exact sameDegree_reciprocity hP hR hPM hRM hPR hPRdeg hRdvd hPdvd
  · obtain ⟨ha41, hd11⟩ := hPSmut
    have hSdvd : S ∣ geomSum P 2 := by
      rw [hEqP2]
      exact dvd_third_four_pow_of_exp_one hd11
    have hPdvd : P ∣ geomSum S 2 := by
      rw [hEqS2]
      exact dvd_first_four_pow_of_exp_one ha41
    exact sameDegree_reciprocity hP hS hPM hSM hPS hPSdeg hSdvd hPdvd
  · obtain ⟨hb31, hc21⟩ := hQRmut
    have hRdvd : R ∣ geomSum Q 2 := by
      rw [hEqQ2]
      exact dvd_second_four_pow_of_exp_one hc21
    have hQdvd : Q ∣ geomSum R 2 := by
      rw [hEqR2]
      exact dvd_second_four_pow_of_exp_one hb31
    exact sameDegree_reciprocity hQ hR hQM hRM hQR
      (hPQdeg.symm.trans hPRdeg) hRdvd hQdvd
  · obtain ⟨hb41, hd21⟩ := hQSmut
    have hSdvd : S ∣ geomSum Q 2 := by
      rw [hEqQ2]
      exact dvd_third_four_pow_of_exp_one hd21
    have hQdvd : Q ∣ geomSum S 2 := by
      rw [hEqS2]
      exact dvd_second_four_pow_of_exp_one hb41
    exact sameDegree_reciprocity hQ hS hQM hSM hQS
      (hPQdeg.symm.trans hPSdeg) hSdvd hQdvd
  · obtain ⟨hc41, hd31⟩ := hRSmut
    have hSdvd : S ∣ geomSum R 2 := by
      rw [hEqR2]
      exact dvd_third_four_pow_of_exp_one hd31
    have hRdvd : R ∣ geomSum S 2 := by
      rw [hEqS2]
      exact dvd_third_four_pow_of_exp_one hc41
    exact sameDegree_reciprocity hR hS hRM hSM hRS
      (hPRdeg.symm.trans hPSdeg) hSdvd hRdvd

end

end FormalDerivativeSylvester
