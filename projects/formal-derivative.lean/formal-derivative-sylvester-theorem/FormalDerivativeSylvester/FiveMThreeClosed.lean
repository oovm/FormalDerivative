import FormalDerivativeSylvester.FiveMCostClassification
import FormalDerivativeSylvester.CommonQuadraticDivisor

set_option maxHeartbeats 12800000

/-!
# 四最小点配置的 `m=3` 关闭

导数代价迫使大点行半指数 `e=1`，且四个大点行指数为 `(3,1,1,1)` 的一个排列。
特殊的 `3` 所在行以及另一个命中 `T` 的行都指向对方；后者的指数守恒迫使其
三个内部入项全为一。两个未命中 `T` 的最小行均为二次几何和，并同时被该命中
素位整除，由同度公共二次因子引理矛盾。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

private theorem normalized_m_three_degree
    {a k e δ : ℕ} (hδ : 0 < δ)
    (hdeg : 2 * a * δ = k * δ + e * (3 * δ)) :
    2 * a = k + 3 * e := by
  apply Nat.mul_right_cancel hδ
  exact hdeg.trans (by rw [Nat.add_mul]; ring)

private theorem normalized_large_row_sum_three
    {a b c d e δ : ℕ} (hδ : 0 < δ)
    (hdeg : 2 * e * (3 * δ) = a * δ + b * δ + c * δ + d * δ) :
    a + b + c + d = 6 * e := by
  have h' : (6 * e) * δ = (a + b + c + d) * δ := by
    calc
      (6 * e) * δ = 2 * e * (3 * δ) := by ring
      _ = a * δ + b * δ + c * δ + d * δ := hdeg
      _ = (a + b + c + d) * δ := by ring
  exact (Nat.mul_right_cancel hδ h').symm

private theorem one_or_two_of_positive_twice_le_four
    {e : ℕ} (he0 : 0 < e) (he : 2 * e ≤ 4) : e = 1 ∨ e = 2 := by
  omega

private theorem four_binary_sum_le_four
    {x y z w : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) (hw : w ≤ 1) :
    x + y + z + w ≤ 4 := by
  omega

private theorem all_one_of_four_binary_sum_four
    {x y z w : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) (hw : w ≤ 1)
    (hsum : x + y + z + w = 4) : x = 1 ∧ y = 1 ∧ z = 1 ∧ w = 1 := by
  omega

private theorem one_hit_of_three_binary
    {x y z : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hsum : x + y + z = 1) :
    (x = 1 ∧ y = 0 ∧ z = 0) ∨
      (y = 1 ∧ x = 0 ∧ z = 0) ∨
      (z = 1 ∧ x = 0 ∧ y = 0) := by
  omega

private theorem m_three_hit_half_two
    {a c k : ℕ} (ha0 : 0 < a)
    (hcons : 2 * a = c + 1) (hdeg : 2 * a = k + 3) (hc3 : c ≤ 3) :
    a = 2 ∧ c = 3 := by
  omega

private theorem m_three_zero_half_one
    {a k : ℕ} (ha0 : 0 < a) (hdeg : 2 * a = k) (hk3 : k ≤ 3) : a = 1 := by
  omega

private theorem m_three_zero_half_of_norm
    {a k e : ℕ} (ha0 : 0 < a) (hnorm : 2 * a = k + 3 * e)
    (he : e = 0) (hk3 : k ≤ 3) : a = 1 := by
  apply m_three_zero_half_one ha0 _ hk3
  calc
    2 * a = k + 3 * e := hnorm
    _ = k := by rw [he]; ring

private theorem conservation_replace
    {a x y z A B : ℕ} (hcons : 2 * a = x + y + z + A) (hA : A = B) :
    2 * a = x + y + z + B := by
  rw [hcons, hA]

private theorem rest_after_first
    {x y z w : ℕ} (hsum : x + y + z + w = 2) (hx : x = 1) : y + z + w = 1 := by
  omega

private theorem rest_after_second
    {x y z w : ℕ} (hsum : x + y + z + w = 2) (hy : y = 1) : x + z + w = 1 := by
  omega

private theorem rest_after_third
    {x y z w : ℕ} (hsum : x + y + z + w = 2) (hz : z = 1) : x + y + w = 1 := by
  omega

private theorem rest_after_fourth
    {x y z w : ℕ} (hsum : x + y + z + w = 2) (hw : w = 1) : x + y + z = 1 := by
  omega

private theorem m_three_pos_of_weak_cost
    {a b c d : ℕ} (hsum : a + b + c + d = 6)
    (hweak : (a - 1) + (b - 1) + (c - 1) + (d - 1) < 3) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d := by
  omega

private theorem m_three_large_exp_pos_of_hit
    {a c k A : ℕ} (_ha0 : 0 < a) (hcons : 2 * a = c + A)
    (hc3 : c ≤ 3) (hnorm : 2 * a = k + 3) (hk3 : k ≤ 3) : 0 < A := by
  omega

private theorem m_three_special_hit
    {a c k A e : ℕ} (_ha0 : 0 < a) (hcons : 2 * a = c + A)
    (hA : A = 3) (hc3 : c ≤ 3) (hnorm : 2 * a = k + 3 * e)
    (hk3 : k ≤ 3) (he1 : e ≤ 1) : e = 1 := by
  omega

private theorem all_one_of_three_binary_sum_three
    {x y z : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hsum : x + y + z = 3) : x = 1 ∧ y = 1 ∧ z = 1 := by
  omega

private theorem three_binary_sum_le_three
    {x y z : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) : x + y + z ≤ 3 := by
  omega

private theorem m_three_hit_all_in
    {a x y z k A e : ℕ} (_ha0 : 0 < a)
    (hcons : 2 * a = x + y + z + A) (hA : A = 1)
    (hdeg : 2 * a = k + 3 * e) (he : e = 1) (hk3 : k ≤ 3)
    (hx1 : x ≤ 1) (hy1 : y ≤ 1) (hz1 : z ≤ 1) :
    x = 1 ∧ y = 1 ∧ z = 1 := by
  omega

private theorem first_target_dvd_quadratic
    {Z X U V T : F2Poly} {a h u v e : ℕ}
    (ha : a = 1) (hh : h = 1) (he : e = 0)
    (hEq : geomSum Z (2 * a) = X ^ h * U ^ u * V ^ v * T ^ e) :
    X ∣ geomSum Z 2 := by
  have h2a : 2 * a = 2 := by omega
  rw [h2a] at hEq
  rw [hEq]
  refine ⟨U ^ u * V ^ v, ?_⟩
  rw [hh, he]
  simp only [pow_one, pow_zero, mul_one]
  ring

private theorem second_target_dvd_quadratic
    {Z X U V T : F2Poly} {a h u v e : ℕ}
    (ha : a = 1) (hh : h = 1) (he : e = 0)
    (hEq : geomSum Z (2 * a) = U ^ u * X ^ h * V ^ v * T ^ e) :
    X ∣ geomSum Z 2 := by
  have h2a : 2 * a = 2 := by omega
  rw [h2a] at hEq
  rw [hEq]
  refine ⟨U ^ u * V ^ v, ?_⟩
  rw [hh, he]
  simp only [pow_one, pow_zero, mul_one]
  ring

private theorem third_target_dvd_quadratic
    {Z X U V T : F2Poly} {a h u v e : ℕ}
    (ha : a = 1) (hh : h = 1) (he : e = 0)
    (hEq : geomSum Z (2 * a) = U ^ u * V ^ v * X ^ h * T ^ e) :
    X ∣ geomSum Z 2 := by
  have h2a : 2 * a = 2 := by omega
  rw [h2a] at hEq
  rw [hEq]
  refine ⟨U ^ u * V ^ v, ?_⟩
  rw [hh, he]
  simp only [pow_one, pow_zero, mul_one]
  ring

/-- 四最小点、`deg T=3deg P` 的局部 Euler 系统不可能成立。 -/
theorem no_m_three_four_minimal_local_system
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
    (hmD : T.natDegree = 3 * P.natDegree) : False := by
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
  have hdegP' : 2 * a * P.natDegree =
      (b1 + c1 + d1) * P.natDegree + e1 * (3 * P.natDegree) := by
    have h := hdegP
    rw [← hPQdeg, ← hPRdeg, ← hPSdeg, hmD] at h
    rw [← Nat.add_mul, ← Nat.add_mul] at h
    exact h
  have hdegQ' : 2 * b * P.natDegree =
      (a2 + c2 + d2) * P.natDegree + e2 * (3 * P.natDegree) := by
    have h := hdegQ
    rw [← hPQdeg, ← hPRdeg, ← hPSdeg, hmD] at h
    rw [← Nat.add_mul, ← Nat.add_mul] at h
    exact h
  have hdegR' : 2 * c * P.natDegree =
      (a3 + b3 + d3) * P.natDegree + e3 * (3 * P.natDegree) := by
    have h := hdegR
    rw [← hPQdeg, ← hPRdeg, ← hPSdeg, hmD] at h
    rw [← Nat.add_mul, ← Nat.add_mul] at h
    exact h
  have hdegS' : 2 * d * P.natDegree =
      (a4 + b4 + c4) * P.natDegree + e4 * (3 * P.natDegree) := by
    have h := hdegS
    rw [← hPQdeg, ← hPRdeg, ← hPSdeg, hmD] at h
    rw [← Nat.add_mul, ← Nat.add_mul] at h
    exact h
  have normP := normalized_m_three_degree hδ hdegP'
  have normQ := normalized_m_three_degree hδ hdegQ'
  have normR := normalized_m_three_degree hδ hdegR'
  have normS := normalized_m_three_degree hδ hdegS'
  have hkP := three_binary_sum_le_three hPb.1 hPb.2.1 hPb.2.2.1
  have hkQ := three_binary_sum_le_three hQb.1 hQb.2.1 hQb.2.2.1
  have hkR := three_binary_sum_le_three hRb.1 hRb.2.1 hRb.2.2.1
  have hkS := three_binary_sum_le_three hSb.1 hSb.2.1 hSb.2.2.1
  have hdegQR : Q.natDegree = R.natDegree := hPQdeg.symm.trans hPRdeg
  have hdegQS : Q.natDegree = S.natDegree := hPQdeg.symm.trans hPSdeg
  have hdegRS : R.natDegree = S.natDegree := hPRdeg.symm.trans hPSdeg
  have hdegT' : 2 * e * (3 * P.natDegree) =
      a5 * P.natDegree + b5 * P.natDegree + c5 * P.natDegree + d5 * P.natDegree := by
    have h := hdegT
    rw [hmD, ← hPQdeg, ← hPRdeg, ← hPSdeg] at h
    exact h
  have hsumA := normalized_large_row_sum_three hδ hdegT'
  have he12 : e = 1 ∨ e = 2 := by
    apply one_or_two_of_positive_twice_le_four he0
    rw [hconsT]
    exact (four_binary_sum_le_four hPb.2.2.2 hQb.2.2.2 hRb.2.2.2 hSb.2.2.2)
  have hApos : 0 < a5 ∧ 0 < b5 ∧ 0 < c5 ∧ 0 < d5 := by
    rcases he12 with he1 | he2
    · have hder := large_row_derivative_sum_lt
        hT hTM he0 hP.ne_zero hQ.ne_zero hR.ne_zero hS.ne_zero
        hPQdeg.symm hPRdeg.symm hPSdeg.symm hEqT
      rw [he1] at hder
      have hder' : ((a5 - 1) + (b5 - 1) + (c5 - 1) + (d5 - 1)) * P.natDegree <
          3 * P.natDegree := by
        rw [hmD] at hder
        simpa using hder
      have hlt : (a5 - 1) + (b5 - 1) + (c5 - 1) + (d5 - 1) < 3 :=
        (Nat.mul_lt_mul_right hδ).mp hder'
      have hsum6 : a5 + b5 + c5 + d5 = 6 := by
        rw [he1] at hsumA
        simpa using hsumA
      exact m_three_pos_of_weak_cost hsum6 hlt
    · have heAll : e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1 := by
        apply all_one_of_four_binary_sum_four
          hPb.2.2.2 hQb.2.2.2 hRb.2.2.2 hSb.2.2.2
        rw [← hconsT, he2]
      have hca := three_binary_sum_le_three hQb.1 hRb.1 hSb.1
      have hcb := three_binary_sum_le_three hPb.1 hRb.2.1 hSb.2.1
      have hcc := three_binary_sum_le_three hPb.2.1 hQb.2.1 hSb.2.2.1
      have hcd := three_binary_sum_le_three hPb.2.2.1 hQb.2.2.1 hRb.2.2.1
      have hka := three_binary_sum_le_three hPb.1 hPb.2.1 hPb.2.2.1
      have hkb := three_binary_sum_le_three hQb.1 hQb.2.1 hQb.2.2.1
      have hkc := three_binary_sum_le_three hRb.1 hRb.2.1 hRb.2.2.1
      have hkd := three_binary_sum_le_three hSb.1 hSb.2.1 hSb.2.2.1
      exact ⟨m_three_large_exp_pos_of_hit ha0 hconsP hca (by simpa [heAll.1] using normP) hka,
        m_three_large_exp_pos_of_hit hb0 hconsQ hcb (by simpa [heAll.2.1] using normQ) hkb,
        m_three_large_exp_pos_of_hit hc0 hconsR hcc (by simpa [heAll.2.2.1] using normR) hkc,
        m_three_large_exp_pos_of_hit hd0 hconsS hcd (by simpa [heAll.2.2.2] using normS) hkd⟩
  have hcost := large_row_cost_sum_lt_three
    hP hPM hQ hQM hR hRM hS hSM hT hTM
    hPQ hPR hPS hQR hQS hRS hPT hQT hRT hST
    he0 hApos.1 hApos.2.1 hApos.2.2.1 hApos.2.2.2
    hmD hPQdeg.symm hPRdeg.symm hPSdeg.symm hEqT
  have heOne : e = 1 :=
    e_eq_one_of_sum_six_e_and_cost_lt_three he0 hsumA hcost
  rw [heOne] at hsumA
  have hhitTotal : e1 + e2 + e3 + e4 = 2 := by
    rw [← hconsT, heOne]
  have hclass := four_cost_sum_lt_three_of_sum_six
    hApos.1 hApos.2.1 hApos.2.2.1 hApos.2.2.2 hsumA hcost
  rcases hclass with
    ⟨ha5, hb5, hc5, hd5⟩ |
    ⟨hb5, ha5, hc5, hd5⟩ |
    ⟨hc5, ha5, hb5, hd5⟩ |
    ⟨hd5, ha5, hb5, hc5⟩
  · -- 特殊位为 P。
    have hca := three_binary_sum_le_three hQb.1 hRb.1 hSb.1
    have heP : e1 = 1 :=
      m_three_special_hit ha0 hconsP ha5 hca normP hkP hPb.2.2.2
    have hrest := rest_after_first hhitTotal heP
    obtain ⟨heH, heZ1, heZ2⟩ | ⟨heH, heZ1, heZ2⟩ | ⟨heH, heZ1, heZ2⟩ :=
      one_hit_of_three_binary hQb.2.2.2 hRb.2.2.2 hSb.2.2.2 hrest
    · -- H=Q，零行为 R,S。
      have hconsQ' := conservation_replace hconsQ hb5
      obtain ⟨hb1, hb3, hb4⟩ := m_three_hit_all_in hb0 hconsQ' rfl normQ heH hkQ
        hPb.1 hRb.2.1 hSb.2.1
      have hc1 := m_three_zero_half_of_norm hc0 normR heZ1 hkR
      have hd1 := m_three_zero_half_of_norm hd0 normS heZ2 hkS
      have hQdvdR := second_target_dvd_quadratic hc1 hb3 heZ1 hEqR
      have hQdvdS := second_target_dvd_quadratic hd1 hb4 heZ2 hEqS
      exact no_common_sameDegree_dvd_geomSum_two
        hR hRM hS hSM hQ hQM hdegQR.symm hdegQS.symm hR0 hS0 hRS hQdvdR hQdvdS
    · -- H=R，零行为 Q,S。
      have hconsR' := conservation_replace hconsR hc5
      obtain ⟨hc1, hc2', hc4⟩ := m_three_hit_all_in hc0 hconsR' rfl normR heH hkR
        hPb.2.1 hQb.2.1 hSb.2.2.1
      have hb1 := m_three_zero_half_of_norm hb0 normQ heZ1 hkQ
      have hd1 := m_three_zero_half_of_norm hd0 normS heZ2 hkS
      have hRdvdQ := second_target_dvd_quadratic hb1 hc2' heZ1 hEqQ
      have hRdvdS := third_target_dvd_quadratic hd1 hc4 heZ2 hEqS
      exact no_common_sameDegree_dvd_geomSum_two
        hQ hQM hS hSM hR hRM hdegQR hdegRS.symm hQ0 hS0 hQS hRdvdQ hRdvdS
    · -- H=S，零行为 Q,R。
      have hconsS' := conservation_replace hconsS hd5
      obtain ⟨hd1, hd2', hd3⟩ := m_three_hit_all_in hd0 hconsS' rfl normS heH hkS
        hPb.2.2.1 hQb.2.2.1 hRb.2.2.1
      have hb1 := m_three_zero_half_of_norm hb0 normQ heZ1 hkQ
      have hc1 := m_three_zero_half_of_norm hc0 normR heZ2 hkR
      have hSdvdQ := third_target_dvd_quadratic hb1 hd2' heZ1 hEqQ
      have hSdvdR := third_target_dvd_quadratic hc1 hd3 heZ2 hEqR
      exact no_common_sameDegree_dvd_geomSum_two
        hQ hQM hR hRM hS hSM hdegQS hdegRS hQ0 hR0 hQR hSdvdQ hSdvdR
  · -- 特殊位为 Q。
    have hcb := three_binary_sum_le_three hPb.1 hRb.2.1 hSb.2.1
    have heQ : e2 = 1 :=
      m_three_special_hit hb0 hconsQ hb5 hcb normQ hkQ hQb.2.2.2
    have hrest := rest_after_second hhitTotal heQ
    obtain ⟨heH, heZ1, heZ2⟩ | ⟨heH, heZ1, heZ2⟩ | ⟨heH, heZ1, heZ2⟩ :=
      one_hit_of_three_binary hPb.2.2.2 hRb.2.2.2 hSb.2.2.2 hrest
    · -- H=P，零行为 R,S。
      have hconsP' := conservation_replace hconsP ha5
      obtain ⟨ha2', ha3, ha4⟩ := m_three_hit_all_in ha0 hconsP' rfl normP heH hkP
        hQb.1 hRb.1 hSb.1
      have hc1 := m_three_zero_half_of_norm hc0 normR heZ1 hkR
      have hd1 := m_three_zero_half_of_norm hd0 normS heZ2 hkS
      have hPdvdR := first_target_dvd_quadratic hc1 ha3 heZ1 hEqR
      have hPdvdS := first_target_dvd_quadratic hd1 ha4 heZ2 hEqS
      exact no_common_sameDegree_dvd_geomSum_two
        hR hRM hS hSM hP hPM hPRdeg.symm hPSdeg.symm hR0 hS0 hRS hPdvdR hPdvdS
    · -- H=R，零行为 P,S。
      have hconsR' := conservation_replace hconsR hc5
      obtain ⟨hc1, hc2', hc4⟩ := m_three_hit_all_in hc0 hconsR' rfl normR heH hkR
        hPb.2.1 hQb.2.1 hSb.2.2.1
      have ha1 := m_three_zero_half_of_norm ha0 normP heZ1 hkP
      have hd1 := m_three_zero_half_of_norm hd0 normS heZ2 hkS
      have hRdvdP := second_target_dvd_quadratic ha1 hc1 heZ1 hEqP
      have hRdvdS := third_target_dvd_quadratic hd1 hc4 heZ2 hEqS
      exact no_common_sameDegree_dvd_geomSum_two
        hP hPM hS hSM hR hRM hPRdeg hdegRS.symm hP0 hS0 hPS hRdvdP hRdvdS
    · -- H=S，零行为 P,R。
      have hconsS' := conservation_replace hconsS hd5
      obtain ⟨hd1, hd2', hd3⟩ := m_three_hit_all_in hd0 hconsS' rfl normS heH hkS
        hPb.2.2.1 hQb.2.2.1 hRb.2.2.1
      have ha1 := m_three_zero_half_of_norm ha0 normP heZ1 hkP
      have hc1 := m_three_zero_half_of_norm hc0 normR heZ2 hkR
      have hSdvdP := third_target_dvd_quadratic ha1 hd1 heZ1 hEqP
      have hSdvdR := third_target_dvd_quadratic hc1 hd3 heZ2 hEqR
      exact no_common_sameDegree_dvd_geomSum_two
        hP hPM hR hRM hS hSM hPSdeg hdegRS hP0 hR0 hPR hSdvdP hSdvdR
  · -- 特殊位为 R。
    have hcc := three_binary_sum_le_three hPb.2.1 hQb.2.1 hSb.2.2.1
    have heR : e3 = 1 :=
      m_three_special_hit hc0 hconsR hc5 hcc normR hkR hRb.2.2.2
    have hrest := rest_after_third hhitTotal heR
    obtain ⟨heH, heZ1, heZ2⟩ | ⟨heH, heZ1, heZ2⟩ | ⟨heH, heZ1, heZ2⟩ :=
      one_hit_of_three_binary hPb.2.2.2 hQb.2.2.2 hSb.2.2.2 hrest
    · -- H=P，零行为 Q,S。
      have hconsP' := conservation_replace hconsP ha5
      obtain ⟨ha2', ha3, ha4⟩ := m_three_hit_all_in ha0 hconsP' rfl normP heH hkP
        hQb.1 hRb.1 hSb.1
      have hb1 := m_three_zero_half_of_norm hb0 normQ heZ1 hkQ
      have hd1 := m_three_zero_half_of_norm hd0 normS heZ2 hkS
      have hPdvdQ := first_target_dvd_quadratic hb1 ha2' heZ1 hEqQ
      have hPdvdS := first_target_dvd_quadratic hd1 ha4 heZ2 hEqS
      exact no_common_sameDegree_dvd_geomSum_two
        hQ hQM hS hSM hP hPM hPQdeg.symm hPSdeg.symm hQ0 hS0 hQS hPdvdQ hPdvdS
    · -- H=Q，零行为 P,S。
      have hconsQ' := conservation_replace hconsQ hb5
      obtain ⟨hb1, hb3, hb4⟩ := m_three_hit_all_in hb0 hconsQ' rfl normQ heH hkQ
        hPb.1 hRb.2.1 hSb.2.1
      have ha1 := m_three_zero_half_of_norm ha0 normP heZ1 hkP
      have hd1 := m_three_zero_half_of_norm hd0 normS heZ2 hkS
      have hQdvdP := first_target_dvd_quadratic ha1 hb1 heZ1 hEqP
      have hQdvdS := second_target_dvd_quadratic hd1 hb4 heZ2 hEqS
      exact no_common_sameDegree_dvd_geomSum_two
        hP hPM hS hSM hQ hQM hPQdeg hdegQS.symm hP0 hS0 hPS hQdvdP hQdvdS
    · -- H=S，零行为 P,Q。
      have hconsS' := conservation_replace hconsS hd5
      obtain ⟨hd1, hd2', hd3⟩ := m_three_hit_all_in hd0 hconsS' rfl normS heH hkS
        hPb.2.2.1 hQb.2.2.1 hRb.2.2.1
      have ha1 := m_three_zero_half_of_norm ha0 normP heZ1 hkP
      have hb1 := m_three_zero_half_of_norm hb0 normQ heZ2 hkQ
      have hSdvdP := third_target_dvd_quadratic ha1 hd1 heZ1 hEqP
      have hSdvdQ := third_target_dvd_quadratic hb1 hd2' heZ2 hEqQ
      exact no_common_sameDegree_dvd_geomSum_two
        hP hPM hQ hQM hS hSM hPSdeg hdegQS hP0 hQ0 hPQ hSdvdP hSdvdQ
  · -- 特殊位为 S。
    have hcd := three_binary_sum_le_three hPb.2.2.1 hQb.2.2.1 hRb.2.2.1
    have heS : e4 = 1 :=
      m_three_special_hit hd0 hconsS hd5 hcd normS hkS hSb.2.2.2
    have hrest := rest_after_fourth hhitTotal heS
    obtain ⟨heH, heZ1, heZ2⟩ | ⟨heH, heZ1, heZ2⟩ | ⟨heH, heZ1, heZ2⟩ :=
      one_hit_of_three_binary hPb.2.2.2 hQb.2.2.2 hRb.2.2.2 hrest
    · -- H=P，零行为 Q,R。
      have hconsP' := conservation_replace hconsP ha5
      obtain ⟨ha2', ha3, ha4⟩ := m_three_hit_all_in ha0 hconsP' rfl normP heH hkP
        hQb.1 hRb.1 hSb.1
      have hb1 := m_three_zero_half_of_norm hb0 normQ heZ1 hkQ
      have hc1 := m_three_zero_half_of_norm hc0 normR heZ2 hkR
      have hPdvdQ := first_target_dvd_quadratic hb1 ha2' heZ1 hEqQ
      have hPdvdR := first_target_dvd_quadratic hc1 ha3 heZ2 hEqR
      exact no_common_sameDegree_dvd_geomSum_two
        hQ hQM hR hRM hP hPM hPQdeg.symm hPRdeg.symm hQ0 hR0 hQR hPdvdQ hPdvdR
    · -- H=Q，零行为 P,R。
      have hconsQ' := conservation_replace hconsQ hb5
      obtain ⟨hb1, hb3, hb4⟩ := m_three_hit_all_in hb0 hconsQ' rfl normQ heH hkQ
        hPb.1 hRb.2.1 hSb.2.1
      have ha1 := m_three_zero_half_of_norm ha0 normP heZ1 hkP
      have hc1 := m_three_zero_half_of_norm hc0 normR heZ2 hkR
      have hQdvdP := first_target_dvd_quadratic ha1 hb1 heZ1 hEqP
      have hQdvdR := second_target_dvd_quadratic hc1 hb3 heZ2 hEqR
      exact no_common_sameDegree_dvd_geomSum_two
        hP hPM hR hRM hQ hQM hPQdeg hdegQR.symm hP0 hR0 hPR hQdvdP hQdvdR
    · -- H=R，零行为 P,Q。
      have hconsR' := conservation_replace hconsR hc5
      obtain ⟨hc1, hc2', hc4⟩ := m_three_hit_all_in hc0 hconsR' rfl normR heH hkR
        hPb.2.1 hQb.2.1 hSb.2.2.1
      have ha1 := m_three_zero_half_of_norm ha0 normP heZ1 hkP
      have hb1 := m_three_zero_half_of_norm hb0 normQ heZ2 hkQ
      have hRdvdP := second_target_dvd_quadratic ha1 hc1 heZ1 hEqP
      have hRdvdQ := second_target_dvd_quadratic hb1 hc2' heZ2 hEqQ
      exact no_common_sameDegree_dvd_geomSum_two
        hP hPM hQ hQM hR hRM hPRdeg hdegQR hP0 hQ0 hPQ hRdvdP hRdvdQ

end

end FormalDerivativeSylvester
