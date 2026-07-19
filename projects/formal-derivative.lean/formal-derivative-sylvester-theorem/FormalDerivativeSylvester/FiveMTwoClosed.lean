import FormalDerivativeSylvester.FiveMTwoPairs

set_option maxHeartbeats 6400000

/-!
# 四最小点配置的 `m=2` 分支

大点行给出 `e=1` 和 `a5=b5=c5=d5=1`。四个最小行在大点行上的指数之和
为二，故恰有两个命中行。命中行的原半指数均为二，其指数守恒又迫使另外三行
都在该素位贡献一次。于是两个未命中大点的行同时指向两个命中素数，其次数
方程迫使自身半指数为一、相互之间的指数为零，最终得到相同的二次几何和。
六个无序命中位置均归结为同一个矛盾。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

private theorem all_one_of_three_binary_sum
    {x y z : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hsum : x + y + z = 3) : x = 1 ∧ y = 1 ∧ z = 1 := by
  omega

private theorem two_hit_configurations
    {e1 e2 e3 e4 : ℕ}
    (h1 : e1 ≤ 1) (h2 : e2 ≤ 1) (h3 : e3 ≤ 1) (h4 : e4 ≤ 1)
    (hsum : e1 + e2 + e3 + e4 = 2) :
    (e1 = 1 ∧ e2 = 1 ∧ e3 = 0 ∧ e4 = 0) ∨
    (e1 = 1 ∧ e3 = 1 ∧ e2 = 0 ∧ e4 = 0) ∨
    (e1 = 1 ∧ e4 = 1 ∧ e2 = 0 ∧ e3 = 0) ∨
    (e2 = 1 ∧ e3 = 1 ∧ e1 = 0 ∧ e4 = 0) ∨
    (e2 = 1 ∧ e4 = 1 ∧ e1 = 0 ∧ e3 = 0) ∨
    (e3 = 1 ∧ e4 = 1 ∧ e1 = 0 ∧ e2 = 0) := by
  omega

private theorem normalized_m_two_degree
    {a u v w e δ : ℕ} (hδ : 0 < δ)
    (hdeg : 2 * a * δ = u * δ + v * δ + w * δ + e * (2 * δ)) :
    2 * a = u + v + w + 2 * e := by
  apply Nat.mul_right_cancel hδ
  calc
    2 * a * δ = u * δ + v * δ + w * δ + e * (2 * δ) := hdeg
    _ = (u + v + w + 2 * e) * δ := by ring

/-- 第一个内部位置为零时，另两个一次素幂给出二次局部和。 -/
theorem m_two_zero_row_first
    {Z A B C : F2Poly} {az u v w : ℕ}
    (haz0 : 0 < az) (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hw1 : w ≤ 1)
    (hdeg : 2 * az = u + v + w) (hv : v = 1) (hw : w = 1)
    (hEq : geomSum Z (2 * az) = A ^ u * B ^ v * C ^ w) :
    geomSum Z 2 = B * C := by
  have haz1 : az = 1 := by omega
  have hu0 : u = 0 := by omega
  rw [haz1] at hEq
  rw [hEq, hu0, hv, hw]
  simp

/-- 第二个内部位置为零时，另两个一次素幂给出二次局部和。 -/
theorem m_two_zero_row_second
    {Z A B C : F2Poly} {az u v w : ℕ}
    (haz0 : 0 < az) (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hw1 : w ≤ 1)
    (hdeg : 2 * az = u + v + w) (hu : u = 1) (hw : w = 1)
    (hEq : geomSum Z (2 * az) = A ^ u * B ^ v * C ^ w) :
    geomSum Z 2 = A * C := by
  have haz1 : az = 1 := by omega
  have hv0 : v = 0 := by omega
  rw [haz1] at hEq
  rw [hEq, hv0, hu, hw]
  simp

/-- 第三个内部位置为零时，另两个一次素幂给出二次局部和。 -/
theorem m_two_zero_row_third
    {Z A B C : F2Poly} {az u v w : ℕ}
    (haz0 : 0 < az) (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hw1 : w ≤ 1)
    (hdeg : 2 * az = u + v + w) (hu : u = 1) (hv : v = 1)
    (hEq : geomSum Z (2 * az) = A ^ u * B ^ v * C ^ w) :
    geomSum Z 2 = A * B := by
  have haz1 : az = 1 := by omega
  have hw0 : w = 0 := by omega
  rw [haz1] at hEq
  rw [hEq, hw0, hu, hv]
  simp

/-- 四最小点、`m=2` 的局部 Euler 系统不可能成立。 -/
theorem no_m_two_four_minimal_local_system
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
    (hP0 : eval 0 P = 1) (hQ0 : eval 0 Q = 1)
    (hR0 : eval 0 R = 1) (hS0 : eval 0 S = 1)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hPRdeg : P.natDegree = R.natDegree)
    (hPSdeg : P.natDegree = S.natDegree)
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
      a5 * P.natDegree + b5 * Q.natDegree + c5 * R.natDegree + d5 * S.natDegree)
    (hmD : T.natDegree = 2 * P.natDegree) : False := by
  have hδ : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
  have hPb := exponent_le_one_of_geomSum_eq_four_pow_degree_le
    hP hPM hQ hQM hR hRM hS hSM hT hTM hPQ hPR hPS hPT
    hPQdeg.le hPRdeg.le hPSdeg.le (by omega) ha0 hEqP
  have hQb := exponent_le_one_of_geomSum_eq_four_pow_degree_le
    hQ hQM hP hPM hR hRM hS hSM hT hTM
    (fun h => hPQ h.symm) hQR hQS hQT
    hPQdeg.symm.le (by omega) (by omega) (by omega) hb0 hEqQ
  have hRb := exponent_le_one_of_geomSum_eq_four_pow_degree_le
    hR hRM hP hPM hQ hQM hS hSM hT hTM
    (fun h => hPR h.symm) (fun h => hQR h.symm) hRS hRT
    hPRdeg.symm.le (by omega) (by omega) (by omega) hc0 hEqR
  have hSb := exponent_le_one_of_geomSum_eq_four_pow_degree_le
    hS hSM hP hPM hQ hQM hR hRM hT hTM
    (fun h => hPS h.symm) (fun h => hQS h.symm) (fun h => hRS h.symm) hST
    hPSdeg.symm.le (by omega) (by omega) (by omega) hd0 hEqS
  obtain ⟨heOne, ha5, hb5, hc5, hd5⟩ := m_two_large_row_forces_e_one
    hP hPM hQ hQM hR hRM hS hSM hT hTM
    (fun h => hPT h.symm) (fun h => hQT h.symm)
    (fun h => hRT h.symm) (fun h => hST h.symm)
    he0 hmD hPQdeg.symm hPRdeg.symm hPSdeg.symm hdegT hEqT
  have hEqT2 : geomSum T 2 = P * Q * R * S := by
    simpa [heOne, ha5, hb5, hc5, hd5] using hEqT
  have hPdvdT : P ∣ geomSum T 2 := by
    rw [hEqT2]
    exact ⟨Q * R * S, by ring⟩
  have hQdvdT : Q ∣ geomSum T 2 := by
    rw [hEqT2]
    exact ⟨P * R * S, by ring⟩
  have hRdvdT : R ∣ geomSum T 2 := by
    rw [hEqT2]
    exact ⟨P * Q * S, by ring⟩
  have hSdvdT : S ∣ geomSum T 2 := by
    rw [hEqT2]
    exact ⟨P * Q * R, by ring⟩
  have normalizeP : 2 * a = b1 + c1 + d1 + 2 * e1 := by
    have hdeg := hdegP
    rw [← hPQdeg, ← hPRdeg, ← hPSdeg, hmD] at hdeg
    exact normalized_m_two_degree hδ hdeg
  have normalizeQ : 2 * b = a2 + c2 + d2 + 2 * e2 := by
    have hdeg := hdegQ
    rw [← hPQdeg, ← hPRdeg, ← hPSdeg, hmD] at hdeg
    exact normalized_m_two_degree hδ hdeg
  have normalizeR : 2 * c = a3 + b3 + d3 + 2 * e3 := by
    have hdeg := hdegR
    rw [← hPQdeg, ← hPRdeg, ← hPSdeg, hmD] at hdeg
    exact normalized_m_two_degree hδ hdeg
  have normalizeS : 2 * d = a4 + b4 + c4 + 2 * e4 := by
    have hdeg := hdegS
    rw [← hPQdeg, ← hPRdeg, ← hPSdeg, hmD] at hdeg
    exact normalized_m_two_degree hδ hdeg
  have hP_hit : e1 = 1 → a = 2 := by
    intro he
    apply m_two_hit_half_exponent_eq_two hP ha0 hPb.1 hPb.2.1 hPb.2.2.1
    · simpa [he] using normalizeP
    · simpa [he] using hEqP
    · exact hPdvdT
  have hQ_hit : e2 = 1 → b = 2 := by
    intro he
    apply m_two_hit_half_exponent_eq_two hQ hb0 hQb.1 hQb.2.1 hQb.2.2.1
    · simpa [he] using normalizeQ
    · simpa [he] using hEqQ
    · exact hQdvdT
  have hR_hit : e3 = 1 → c = 2 := by
    intro he
    apply m_two_hit_half_exponent_eq_two hR hc0 hRb.1 hRb.2.1 hRb.2.2.1
    · simpa [he] using normalizeR
    · simpa [he] using hEqR
    · exact hRdvdT
  have hS_hit : e4 = 1 → d = 2 := by
    intro he
    apply m_two_hit_half_exponent_eq_two hS hd0 hSb.1 hSb.2.1 hSb.2.2.1
    · simpa [he] using normalizeS
    · simpa [he] using hEqS
    · exact hSdvdT
  have hP_in : a = 2 → a2 = 1 ∧ a3 = 1 ∧ a4 = 1 := by
    intro ha
    have hc : a2 + a3 + a4 = 3 := by
      have h := hconsP
      rw [ha, ha5] at h
      omega
    exact all_one_of_three_binary_sum hQb.1 hRb.1 hSb.1 hc
  have hQ_in : b = 2 → b1 = 1 ∧ b3 = 1 ∧ b4 = 1 := by
    intro hb
    have hc : b1 + b3 + b4 = 3 := by
      have h := hconsQ
      rw [hb, hb5] at h
      omega
    exact all_one_of_three_binary_sum hPb.1 hRb.2.1 hSb.2.1 hc
  have hR_in : c = 2 → c1 = 1 ∧ c2 = 1 ∧ c4 = 1 := by
    intro hc
    have hsum : c1 + c2 + c4 = 3 := by
      have h := hconsR
      rw [hc, hc5] at h
      omega
    exact all_one_of_three_binary_sum hPb.2.1 hQb.2.1 hSb.2.2.1 hsum
  have hS_in : d = 2 → d1 = 1 ∧ d2 = 1 ∧ d3 = 1 := by
    intro hd
    have hsum : d1 + d2 + d3 = 3 := by
      have h := hconsS
      rw [hd, hd5] at h
      omega
    exact all_one_of_three_binary_sum hPb.2.2.1 hQb.2.2.1 hRb.2.2.1 hsum
  have heSum : e1 + e2 + e3 + e4 = 2 := by
    rw [← hconsT, heOne]
  have hconfigs := two_hit_configurations
    hPb.2.2.2 hQb.2.2.2 hRb.2.2.2 hSb.2.2.2 heSum
  rcases hconfigs with
    ⟨he1, he2, he3, he4⟩ | ⟨he1, he3, he2, he4⟩ |
    ⟨he1, he4, he2, he3⟩ | ⟨he2, he3, he1, he4⟩ |
    ⟨he2, he4, he1, he3⟩ | ⟨he3, he4, he1, he2⟩
  · obtain ha2 := hP_hit he1
    obtain hb2 := hQ_hit he2
    obtain ⟨ha21, ha31, ha41⟩ := hP_in ha2
    obtain ⟨hb11, hb31, hb41⟩ := hQ_in hb2
    have hdegR0 : 2 * c = a3 + b3 + d3 := by rw [normalizeR, he3]; simp
    have hEqR0 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3 := by
      rw [hEqR, he3]; simp
    have hEqR2 := m_two_zero_row_third hc0 hRb.1 hRb.2.1 hRb.2.2.1
      hdegR0 ha31 hb31 hEqR0
    have hdegS0 : 2 * d = a4 + b4 + c4 := by rw [normalizeS, he4]; simp
    have hEqS0 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := by
      rw [hEqS, he4]; simp
    have hEqS2 := m_two_zero_row_third hd0 hSb.1 hSb.2.1 hSb.2.2.1
      hdegS0 ha41 hb41 hEqS0
    exact no_eq_geomSum_two_of_distinct_eval_zero_one hR0 hS0 hRS
      (hEqR2.trans hEqS2.symm)
  · obtain ha2 := hP_hit he1
    obtain hc2 := hR_hit he3
    obtain ⟨ha21, ha31, ha41⟩ := hP_in ha2
    obtain ⟨hc11, hc21, hc41⟩ := hR_in hc2
    have hdegQ0 : 2 * b = a2 + c2 + d2 := by rw [normalizeQ, he2]; simp
    have hEqQ0 : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2 := by
      rw [hEqQ, he2]; simp
    have hEqQ2 := m_two_zero_row_third hb0 hQb.1 hQb.2.1 hQb.2.2.1
      hdegQ0 ha21 hc21 hEqQ0
    have hdegS0 : 2 * d = a4 + b4 + c4 := by
      rw [normalizeS, he4]; simp [Nat.add_left_comm]
    have hEqS0 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := by
      rw [hEqS, he4]; simp
    have hEqS2 := m_two_zero_row_second hd0 hSb.1 hSb.2.1 hSb.2.2.1
      hdegS0 ha41 hc41 hEqS0
    exact no_eq_geomSum_two_of_distinct_eval_zero_one hQ0 hS0 hQS
      (hEqQ2.trans hEqS2.symm)
  · obtain ha2 := hP_hit he1
    obtain hd2 := hS_hit he4
    obtain ⟨ha21, ha31, ha41⟩ := hP_in ha2
    obtain ⟨hd11, hd21, hd31⟩ := hS_in hd2
    have hdegQ0 : 2 * b = a2 + c2 + d2 := by
      rw [normalizeQ, he2]; simp [Nat.add_left_comm]
    have hEqQ0 : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2 := by
      rw [hEqQ, he2]; simp
    have hEqQ2 := m_two_zero_row_second hb0 hQb.1 hQb.2.1 hQb.2.2.1
      hdegQ0 ha21 hd21 hEqQ0
    have hdegR0 : 2 * c = a3 + b3 + d3 := by
      rw [normalizeR, he3]; simp [Nat.add_left_comm]
    have hEqR0 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3 := by
      rw [hEqR, he3]; simp
    have hEqR2 := m_two_zero_row_second hc0 hRb.1 hRb.2.1 hRb.2.2.1
      hdegR0 ha31 hd31 hEqR0
    exact no_eq_geomSum_two_of_distinct_eval_zero_one hQ0 hR0 hQR
      (hEqQ2.trans hEqR2.symm)
  · obtain hb2 := hQ_hit he2
    obtain hc2 := hR_hit he3
    obtain ⟨hb11, hb31, hb41⟩ := hQ_in hb2
    obtain ⟨hc11, hc21, hc41⟩ := hR_in hc2
    have hdegP0 : 2 * a = b1 + c1 + d1 := by
      rw [normalizeP, he1]; simp [Nat.add_left_comm]
    have hEqP0 : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1 := by
      rw [hEqP, he1]; simp
    have hEqP2 := m_two_zero_row_third ha0 hPb.1 hPb.2.1 hPb.2.2.1
      hdegP0 hb11 hc11 hEqP0
    have hdegS0 : 2 * d = a4 + b4 + c4 := by
      rw [normalizeS, he4]; simp
    have hEqS0 : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 := by
      rw [hEqS, he4]; simp
    have hEqS2 := m_two_zero_row_first hd0 hSb.1 hSb.2.1 hSb.2.2.1
      hdegS0 hb41 hc41 hEqS0
    exact no_eq_geomSum_two_of_distinct_eval_zero_one hP0 hS0 hPS
      (hEqP2.trans hEqS2.symm)
  · obtain hb2 := hQ_hit he2
    obtain hd2 := hS_hit he4
    obtain ⟨hb11, hb31, hb41⟩ := hQ_in hb2
    obtain ⟨hd11, hd21, hd31⟩ := hS_in hd2
    have hdegP0 : 2 * a = b1 + c1 + d1 := by
      rw [normalizeP, he1]; simp [Nat.add_left_comm]
    have hEqP0 : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1 := by
      rw [hEqP, he1]; simp
    have hEqP2 := m_two_zero_row_second ha0 hPb.1 hPb.2.1 hPb.2.2.1
      hdegP0 hb11 hd11 hEqP0
    have hdegR0 : 2 * c = a3 + b3 + d3 := by
      rw [normalizeR, he3]; simp
    have hEqR0 : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3 := by
      rw [hEqR, he3]; simp
    have hEqR2 := m_two_zero_row_first hc0 hRb.1 hRb.2.1 hRb.2.2.1
      hdegR0 hb31 hd31 hEqR0
    exact no_eq_geomSum_two_of_distinct_eval_zero_one hP0 hR0 hPR
      (hEqP2.trans hEqR2.symm)
  · obtain hc2 := hR_hit he3
    obtain hd2 := hS_hit he4
    obtain ⟨hc11, hc21, hc41⟩ := hR_in hc2
    obtain ⟨hd11, hd21, hd31⟩ := hS_in hd2
    have hdegP0 : 2 * a = b1 + c1 + d1 := by
      rw [normalizeP, he1]; simp [Nat.add_left_comm]
    have hEqP0 : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1 := by
      rw [hEqP, he1]; simp
    have hEqP2 := m_two_zero_row_first ha0 hPb.1 hPb.2.1 hPb.2.2.1
      hdegP0 hc11 hd11 hEqP0
    have hdegQ0 : 2 * b = a2 + c2 + d2 := by
      rw [normalizeQ, he2]; simp [Nat.add_left_comm]
    have hEqQ0 : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2 := by
      rw [hEqQ, he2]; simp
    have hEqQ2 := m_two_zero_row_first hb0 hQb.1 hQb.2.1 hQb.2.2.1
      hdegQ0 hc21 hd21 hEqQ0
    exact no_eq_geomSum_two_of_distinct_eval_zero_one hP0 hQ0 hPQ
      (hEqP2.trans hEqQ2.symm)

end

end FormalDerivativeSylvester
