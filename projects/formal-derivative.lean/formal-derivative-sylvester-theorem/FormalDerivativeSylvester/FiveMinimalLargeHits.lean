import FormalDerivativeSylvester.FiveExponentBounds

/-!
# 四最小点配置中的大次数位命中分类

四个最小行的内部指数和大次数位指数都至多一。设内部三个指数之和为 `k`，
大次数位指数为 `ε∈{0,1}`，则次数方程为 `2aδ=kδ+εD`。

* `ε=0` 迫使 `a=1,k=2`；
* `ε=1` 时存在 `m≥2`，使得 `D=mδ` 且 `2a=k+m`。

四个行共用同一个 `m`。大点的指数守恒还给出命中总数 `2e`，故它只能是
`2` 或 `4`，即 `e=1` 或 `e=2`。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 单行的二进制次数方程分类。 -/
theorem binary_minimal_row_degree
    {a k e δ D : ℕ} (hδ : 0 < δ) (hDlt : δ < D)
    (ha0 : 0 < a) (hk3 : k ≤ 3) (he1 : e ≤ 1)
    (hdeg : 2 * a * δ = k * δ + e * D) :
    (e = 0 ∧ a = 1 ∧ k = 2) ∨
      (e = 1 ∧ ∃ m : ℕ, 2 ≤ m ∧ D = m * δ ∧ 2 * a = k + m) := by
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with he0 | he1'
  · left
    rw [he0, Nat.zero_mul, add_zero] at hdeg
    have h2a : 2 * a = k := Nat.mul_right_cancel hδ hdeg
    exact ⟨he0, by omega, by omega⟩
  · right
    have hk2a : k ≤ 2 * a := by
      by_contra hnot
      have h2ak : 2 * a < k := by omega
      have hle : 2 * a * δ ≤ k * δ :=
        Nat.mul_le_mul_right δ (Nat.le_of_lt h2ak)
      rw [he1', Nat.one_mul] at hdeg
      have hDpos : 0 < D := by omega
      omega
    let m := 2 * a - k
    have h2aeq : 2 * a = k + m := by
      dsimp [m]
      omega
    have hdeg' : 2 * a * δ = k * δ + m * δ := by
      rw [h2aeq, Nat.add_mul]
    rw [he1', Nat.one_mul] at hdeg
    have hDm : D = m * δ := by
      apply Nat.add_left_cancel (n := k * δ)
      exact hdeg.symm.trans hdeg'
    have hm2 : 2 ≤ m := by
      by_contra hnot
      have hm1 : m = 0 ∨ m = 1 := by omega
      rcases hm1 with hm0 | hm1
      · rw [hm0, Nat.zero_mul] at hDm
        omega
      · rw [hm1, Nat.one_mul] at hDm
        omega
    exact ⟨he1', m, hm2, hDm, h2aeq⟩

/-- 四最小点系统的大点命中参数。 -/
theorem four_minimal_large_hit_classification
    {P Q R S T : F2Poly}
    {a b c d e b1 c1 d1 e1 a2 c2 d2 e2 a3 b3 d3 e3 a4 b4 c4 e4 : ℕ}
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
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d) (he0 : 0 < e)
    (hconsT : 2 * e = e1 + e2 + e3 + e4)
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
    (e = 1 ∨ e = 2) ∧ e1 ≤ 1 ∧ e2 ≤ 1 ∧ e3 ≤ 1 ∧ e4 ≤ 1 ∧
      ∃ m : ℕ, 2 ≤ m ∧ T.natDegree = m * P.natDegree ∧
        2 * a = (b1 + c1 + d1) + m * e1 ∧
        2 * b = (a2 + c2 + d2) + m * e2 ∧
        2 * c = (a3 + b3 + d3) + m * e3 ∧
        2 * d = (a4 + b4 + c4) + m * e4 := by
  have hδ : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hP hPM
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
  have he11 := hPbound.2.2.2
  have he21 := hQbound.2.2.2
  have he31 := hRbound.2.2.2
  have he41 := hSbound.2.2.2
  have he12 : e = 1 ∨ e = 2 := by omega
  have hkP3 : b1 + c1 + d1 ≤ 3 := by omega
  have hkQ3 : a2 + c2 + d2 ≤ 3 := by omega
  have hkR3 : a3 + b3 + d3 ≤ 3 := by omega
  have hkS3 : a4 + b4 + c4 ≤ 3 := by omega
  have hdegP' : 2 * a * P.natDegree =
      (b1 + c1 + d1) * P.natDegree + e1 * T.natDegree := by
    rw [← hPQdeg, ← hPRdeg, ← hPSdeg] at hdegP
    rw [← Nat.add_mul, ← Nat.add_mul] at hdegP
    exact hdegP
  have hdegQ' : 2 * b * P.natDegree =
      (a2 + c2 + d2) * P.natDegree + e2 * T.natDegree := by
    rw [← hPQdeg, ← hPRdeg, ← hPSdeg] at hdegQ
    rw [← Nat.add_mul, ← Nat.add_mul] at hdegQ
    exact hdegQ
  have hdegR' : 2 * c * P.natDegree =
      (a3 + b3 + d3) * P.natDegree + e3 * T.natDegree := by
    rw [← hPQdeg, ← hPRdeg, ← hPSdeg] at hdegR
    rw [← Nat.add_mul, ← Nat.add_mul] at hdegR
    exact hdegR
  have hdegS' : 2 * d * P.natDegree =
      (a4 + b4 + c4) * P.natDegree + e4 * T.natDegree := by
    rw [← hPQdeg, ← hPRdeg, ← hPSdeg] at hdegS
    rw [← Nat.add_mul, ← Nat.add_mul] at hdegS
    exact hdegS
  have hrowP := binary_minimal_row_degree hδ hPTlt ha0 hkP3 he11 hdegP'
  have hrowQ := binary_minimal_row_degree hδ hPTlt hb0 hkQ3 he21 hdegQ'
  have hrowR := binary_minimal_row_degree hδ hPTlt hc0 hkR3 he31 hdegR'
  have hrowS := binary_minimal_row_degree hδ hPTlt hd0 hkS3 he41 hdegS'
  have hexists : e1 = 1 ∨ e2 = 1 ∨ e3 = 1 ∨ e4 = 1 := by omega
  have hmExists : ∃ m : ℕ, 2 ≤ m ∧ T.natDegree = m * P.natDegree := by
    rcases hexists with hie | hie | hie | hie
    · rcases hrowP with hzero | hone
      · omega
      · exact ⟨hone.2.choose, hone.2.choose_spec.1, hone.2.choose_spec.2.1⟩
    · rcases hrowQ with hzero | hone
      · omega
      · exact ⟨hone.2.choose, hone.2.choose_spec.1, hone.2.choose_spec.2.1⟩
    · rcases hrowR with hzero | hone
      · omega
      · exact ⟨hone.2.choose, hone.2.choose_spec.1, hone.2.choose_spec.2.1⟩
    · rcases hrowS with hzero | hone
      · omega
      · exact ⟨hone.2.choose, hone.2.choose_spec.1, hone.2.choose_spec.2.1⟩
  obtain ⟨m, hm2, hmD⟩ := hmExists
  have hEqFor : ∀ (x k : ℕ), 0 < x → k ≤ 3 →
      (e : ℕ) → e ≤ 1 →
      2 * x * P.natDegree = k * P.natDegree + e * T.natDegree →
      2 * x = k + m * e := by
    intro x k hx0 hk3 e he1 hdeg
    have hrow := binary_minimal_row_degree hδ hPTlt hx0 hk3 he1 hdeg
    rcases hrow with hzero | hone
    · obtain ⟨he0, hx1, hk2⟩ := hzero
      rw [he0, Nat.mul_zero]
      simp only [hx1, hk2, Nat.mul_one, Nat.add_zero]
    · obtain ⟨heOne, n, hn2, hDn, h2x⟩ := hone
      have hnm : n = m := by
        have hEq : n * P.natDegree = m * P.natDegree := by
          rw [← hDn, ← hmD]
        exact Nat.mul_right_cancel hδ hEq
      subst n
      rw [heOne, Nat.mul_one]
      exact h2x
  have hfinalP := hEqFor a (b1 + c1 + d1) ha0 hkP3 e1 he11 hdegP'
  have hfinalQ := hEqFor b (a2 + c2 + d2) hb0 hkQ3 e2 he21 hdegQ'
  have hfinalR := hEqFor c (a3 + b3 + d3) hc0 hkR3 e3 he31 hdegR'
  have hfinalS := hEqFor d (a4 + b4 + c4) hd0 hkS3 e4 he41 hdegS'
  exact ⟨he12, he11, he21, he31, he41, m, hm2, hmD,
    hfinalP, hfinalQ, hfinalR, hfinalS⟩

end

end FormalDerivativeSylvester
