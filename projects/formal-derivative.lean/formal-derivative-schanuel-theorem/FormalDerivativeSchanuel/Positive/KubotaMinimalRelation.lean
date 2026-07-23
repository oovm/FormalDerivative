import FormalDerivativeSchanuel.Positive.KubotaNormalize
import FormalDerivativeSchanuel.Positive.KubotaEvaluation

/-!
# 极小函数关系自动成为 Kubota 特征向量

设实际函数向量 `L` 满足 `σ(L_i)=A_iL_i+B_i`，且 `P(L)=0`。在所有非零关系中
依次最小化总次数、最高次支撑的基数。扭转保持总次数与最高次指数，因此
`twist P` 仍是同次数的关系；用最高次系数消去后，极小性强制
`twist P = C Q * P`。本文件交付这一装配步骤，不涉及 ABP 提升或具体解析函数。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace FormalDerivativeSchanuel
namespace Kubota

open MvPolynomial

variable {U : Type*} [Field U] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 总次数为 `d` 的支撑部分。 -/
def degreeSupport (P : MvPolynomial ι U) (d : ℕ) : Finset (ι →₀ ℕ) :=
  P.support.filter fun m => m.degree = d

theorem degreeSupport_subset_support (P : MvPolynomial ι U) (d : ℕ) :
    degreeSupport P d ⊆ P.support :=
  Finset.filter_subset _ _

theorem mem_degreeSupport {P : MvPolynomial ι U} {d : ℕ} {m : ι →₀ ℕ} :
    m ∈ degreeSupport P d ↔ m ∈ P.support ∧ m.degree = d := by
  simp [degreeSupport]

/-- 最高次支撑非空。 -/
theorem degreeSupport_totalDegree_nonempty {P : MvPolynomial ι U} (hP : P ≠ 0) :
    (degreeSupport P P.totalDegree).Nonempty := by
  classical
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    exact hP (MvPolynomial.support_eq_empty.mp hempty)
  have hex : ∃ m, m ∈ P.support ∧ P.support.sup' hne (fun m : ι →₀ ℕ => m.degree) = m.degree :=
    Finset.exists_mem_eq_sup' (s := P.support) (H := hne) (fun m : ι →₀ ℕ => m.degree)
  obtain ⟨m, hm, hsup⟩ := hex
  refine ⟨m, mem_degreeSupport.mpr ⟨hm, ?_⟩⟩
  have hsupEq : P.support.sup' hne (fun m : ι →₀ ℕ => m.degree) =
      P.totalDegree := by
    rw [Finset.sup'_eq_sup hne]
    rfl
  rw [← hsupEq]
  exact hsup.symm

/-- 最高次支撑中的指数都具有总次数 `d`。 -/
theorem degreeSupport_degree_eq {P : MvPolynomial ι U} {d : ℕ}
    {m : ι →₀ ℕ} (hm : m ∈ degreeSupport P d) : m.degree = d :=
  (mem_degreeSupport.mp hm).2

/-- 扭转在最高次支撑上的系数公式。 -/
theorem coeff_twist_eq_of_mem_degreeSupport
    (σ : U ≃+* U) (A B : ι → U) (_hA : ∀ i, A i ≠ 0)
    (P : MvPolynomial ι U) {d : ℕ} {m : ι →₀ ℕ}
    (hd : d = P.totalDegree) (hm : m ∈ degreeSupport P d) :
    (twist σ A B P).coeff m =
      σ (P.coeff m) * ∏ i ∈ m.support, A i ^ m i := by
  apply coeff_twist_of_degree_le
  intro ν hν
  have hle : ν.degree ≤ P.totalDegree := by
    exact le_totalDegree hν
  have hmd : m.degree = P.totalDegree := by
    rw [← hd]
    exact (mem_degreeSupport.mp hm).2
  rw [hmd]
  exact le_totalDegree hν

/-- 最高次单项式的扭转系数非零。 -/
theorem coeff_twist_ne_zero_of_mem_degreeSupport
    (σ : U ≃+* U) (A B : ι → U) (hA : ∀ i, A i ≠ 0)
    {P : MvPolynomial ι U} {d : ℕ} {m : ι →₀ ℕ}
    (hd : d = P.totalDegree) (hm : m ∈ degreeSupport P d) :
    (twist σ A B P).coeff m ≠ 0 := by
  rw [coeff_twist_eq_of_mem_degreeSupport σ A B hA P hd hm]
  exact mul_ne_zero (map_ne_zero σ |>.mpr (MvPolynomial.mem_support_iff.mp
    (degreeSupport_subset_support P d hm)))
    (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hA i))

/-- 两个同次数关系的最高次系数相消后，最高次支撑严格减小。 -/
theorem degreeSupport_sub_C_mul_lt
    (P R : MvPolynomial ι U) {d : ℕ} {m₀ : ι →₀ ℕ} (a : U)
    (hm₀ : m₀ ∈ degreeSupport P d)
    (hR : ∀ m ∈ degreeSupport R d, m ∈ degreeSupport P d)
    (hcoeff : R.coeff m₀ = a * P.coeff m₀)
    (_hdegP : P.totalDegree ≤ d) (_hdegR : R.totalDegree ≤ d) :
    (degreeSupport (R - C a * P) d).card < (degreeSupport P d).card := by
  classical
  have hsub : degreeSupport (R - C a * P) d ⊆ degreeSupport P d := by
    intro m hm
    have hmsupp : m ∈ (R - C a * P).support := (mem_degreeSupport.mp hm).1
    have hmd : m.degree = d := (mem_degreeSupport.mp hm).2
    have hcoeffsub : R.coeff m - a * P.coeff m ≠ 0 := by
      simpa [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul] using
        MvPolynomial.mem_support_iff.mp hmsupp
    by_cases hRcoeff : R.coeff m = 0
    · have hPcoeff : P.coeff m ≠ 0 := by
        intro hP0
        rw [hRcoeff, hP0, mul_zero, sub_self] at hcoeffsub
        exact hcoeffsub rfl
      exact mem_degreeSupport.mpr ⟨MvPolynomial.mem_support_iff.mpr hPcoeff, hmd⟩
    · have hRm : m ∈ R.support := MvPolynomial.mem_support_iff.mpr hRcoeff
      exact hR m (mem_degreeSupport.mpr ⟨hRm, hmd⟩)
  have hnot : m₀ ∉ degreeSupport (R - C a * P) d := by
    rw [mem_degreeSupport]
    push Not
    intro hsupp hdeg
    have hzero : (R - C a * P).coeff m₀ = 0 := by
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, hcoeff, sub_self]
    exact (MvPolynomial.mem_support_iff.mp hsupp) hzero
  exact Finset.card_lt_card ⟨hsub, fun h => hnot (h hm₀)⟩

/-! ## 关系求值与极小性 -/

/-- 把实际函数值代入多项式得到的关系。 -/
def IsRelationAt (L : ι → U) (P : MvPolynomial ι U) : Prop :=
  aeval L P = 0

theorem isRelationAt_zero (L : ι → U) : IsRelationAt L 0 := by
  simp [IsRelationAt]

theorem isRelationAt_sub {L : ι → U} {P Q : MvPolynomial ι U}
    (hP : IsRelationAt L P) (hQ : IsRelationAt L Q) :
    IsRelationAt L (P - Q) := by
  rw [IsRelationAt, map_sub, hP, hQ, sub_zero]

theorem isRelationAt_C_mul {L : ι → U} (a : U) {P : MvPolynomial ι U}
    (hP : IsRelationAt L P) : IsRelationAt L (C a * P) := by
  rw [IsRelationAt, map_mul, aeval_C, hP, mul_zero]

/-- 扭转保持实际函数向量上的关系：对 `P(L)=0` 施加 `σ` 并使用仿射方程。 -/
theorem isRelationAt_twist
    (σ : U ≃+* U) (A B : ι → U) (L : ι → U)
    (hL : ∀ i, σ (L i) = A i * L i + B i)
    {P : MvPolynomial ι U} (hP : IsRelationAt L P) :
    IsRelationAt L (twist σ A B P) := by
  rw [IsRelationAt, aeval_twist_eq_eval₂ σ A B L hL P]
  have hσ0 : ∀ P : MvPolynomial ι U,
      eval₂ σ.toRingHom (σ ∘ L) P = σ (eval₂ (RingHom.id U) L P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add P Q hP hQ =>
        simp only [eval₂_add, map_add]
        rw [hP, hQ]
    | mul_X P i hP =>
        simp only [eval₂_mul, eval₂_X, map_mul, Function.comp_apply]
        rw [hP]
  rw [hσ0 P]
  have hP' : eval₂ (RingHom.id U) L P = 0 := by
    rw [← aeval_eq_eval₂_id]
    exact hP
  rw [hP', map_zero]

/-- 极小关系的结构：次数最小，且该次数的支撑基数最小。 -/
def MinimalRelation (L : ι → U) (P : MvPolynomial ι U) : Prop :=
  P ≠ 0 ∧ IsRelationAt L P ∧
    (∀ Q : MvPolynomial ι U, Q ≠ 0 → IsRelationAt L Q →
      P.totalDegree ≤ Q.totalDegree) ∧
    (∀ Q : MvPolynomial ι U, Q ≠ 0 → IsRelationAt L Q →
      Q.totalDegree = P.totalDegree →
        (degreeSupport P P.totalDegree).card ≤ (degreeSupport Q P.totalDegree).card)

/-- **极小关系给出扭转特征向量**。 -/
theorem minimalRelation_isEigenWith
    (σ : U ≃+* U) (A B : ι → U) (hA : ∀ i, A i ≠ 0)
    (L : ι → U) (hL : ∀ i, σ (L i) = A i * L i + B i)
    {P : MvPolynomial ι U} (hmin : MinimalRelation L P) :
    ∃ q : U, IsEigenWith σ A B q P := by
  classical
  obtain ⟨hPne, hPrel, hdeg, hcard⟩ := hmin
  let d := P.totalDegree
  let S := degreeSupport P d
  obtain ⟨m₀, hm₀⟩ := degreeSupport_totalDegree_nonempty hPne
  have hd : d = P.totalDegree := rfl
  let a : U := (twist σ A B P).coeff m₀ * (P.coeff m₀)⁻¹
  let R := twist σ A B P
  have hRdeg : R.totalDegree = d := by
    exact totalDegree_twist σ A B hA P
  have hRrel : IsRelationAt L R := isRelationAt_twist σ A B L hL hPrel
  have hRtop : ∀ m ∈ degreeSupport R d, m ∈ degreeSupport P d := by
    intro m hm
    have hmd : m.degree = d := (mem_degreeSupport.mp hm).2
    have hmsupp : m ∈ R.support := (mem_degreeSupport.mp hm).1
    have hmp : m ∈ P.support := by
      by_contra hnot
      have hP0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hnot
      have hRm0 : R.coeff m = 0 := by
        rw [coeff_twist_of_degree_le σ A B P (fun ν hν => by
          have hνd : ν.degree ≤ d := le_totalDegree hν
          rw [hmd]
          exact hνd)]
        rw [hP0, map_zero, zero_mul]
      exact (MvPolynomial.mem_support_iff.mp hmsupp) hRm0
    exact mem_degreeSupport.mpr ⟨hmp, hmd⟩
  have hcoeffm₀ : R.coeff m₀ = a * P.coeff m₀ := by
    have hP0 : P.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp
      (degreeSupport_subset_support P d hm₀)
    dsimp [a, R]
    rw [mul_assoc, inv_mul_cancel₀ hP0, mul_one]
  let Q := R - C a * P
  have hQrel : IsRelationAt L Q :=
    isRelationAt_sub hRrel (isRelationAt_C_mul a hPrel)
  by_cases hQ0 : Q = 0
  · refine ⟨a, ?_⟩
    unfold IsEigenWith
    have hzero : R - C a * P = 0 := hQ0
    exact sub_eq_zero.mp hzero
  · have hQdeg : d ≤ Q.totalDegree := hdeg Q hQ0 hQrel
    have hQdegLe : Q.totalDegree ≤ d := by
      dsimp [Q]
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le hRdeg.le ?_)
      have hneg : (-(C a * P)).totalDegree ≤ d := by
        have hsupp : (-(C a * P)).support = (C a * P).support := by
          ext m
          simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_neg]
          exact neg_ne_zero
        unfold MvPolynomial.totalDegree
        rw [hsupp]
        by_cases ha0 : a = 0
        · have hzero : C a * P = 0 := by rw [ha0, map_zero, zero_mul]
          change (C a * P).totalDegree ≤ d
          rw [hzero, MvPolynomial.totalDegree_zero]
          exact Nat.zero_le d
        · have hCP : (C a * P).totalDegree = P.totalDegree := by
            rw [MvPolynomial.totalDegree_mul_of_isDomain
              (MvPolynomial.C_ne_zero.mpr ha0) hPne,
              MvPolynomial.totalDegree_C, zero_add]
          exact hCP.le.trans_eq rfl
      exact hneg
    have hQeq : Q.totalDegree = d := le_antisymm hQdegLe hQdeg
    have hQcard := hcard Q hQ0 hQrel hQeq
    have hlt : (degreeSupport Q d).card < S.card :=
      degreeSupport_sub_C_mul_lt P R a hm₀ hRtop hcoeffm₀ le_rfl hRdeg.le
    have hcard' : S.card ≤ (degreeSupport Q d).card := by
      simpa [d, S] using hQcard
    exact False.elim ((Nat.not_lt_of_ge hcard') hlt)

/-- 从任意非零关系构造“总次数最小、最高次支撑最小”的关系。 -/
theorem exists_minimalRelation_of_relation (L : ι → U)
    (hex : ∃ P : MvPolynomial ι U, P ≠ 0 ∧ IsRelationAt L P) :
    ∃ P, MinimalRelation L P := by
  classical
  have hDexists : ∃ d, ∃ P : MvPolynomial ι U,
      P ≠ 0 ∧ IsRelationAt L P ∧ P.totalDegree = d := by
    obtain ⟨P, hP0, hPrel⟩ := hex
    exact ⟨P.totalDegree, P, hP0, hPrel, rfl⟩
  let D : ℕ := Nat.find hDexists
  obtain ⟨P, hP0, hPrel, hPD⟩ := Nat.find_spec hDexists
  let N : ℕ := Finset.card (degreeSupport P D)
  have hN : ∃ n, ∃ Q : MvPolynomial ι U, Q ≠ 0 ∧ IsRelationAt L Q ∧
      Q.totalDegree = D ∧ (degreeSupport Q D).card = n :=
    ⟨N, P, hP0, hPrel, hPD, rfl⟩
  let M : ℕ := Nat.find hN
  obtain ⟨Q, hQ0, hQrel, hQD, hQM⟩ := Nat.find_spec hN
  refine ⟨Q, hQ0, hQrel, ?_, ?_⟩
  · intro R hR0 hRrel
    by_contra hlt
    have hlt' : R.totalDegree < Q.totalDegree := Nat.lt_of_not_ge hlt
    have hRD : ∃ P : MvPolynomial ι U, P ≠ 0 ∧ IsRelationAt L P ∧
        P.totalDegree = R.totalDegree := ⟨R, hR0, hRrel, rfl⟩
    have hmin : D ≤ R.totalDegree := Nat.find_min' hDexists hRD
    rw [hQD] at hlt'
    exact (not_lt.mpr hmin) hlt'
  · intro R hR0 hRrel hRdeg
    have hRD : R.totalDegree = D := hRdeg.trans hQD
    have hRmem : ∃ Q : MvPolynomial ι U, Q ≠ 0 ∧ IsRelationAt L Q ∧
        Q.totalDegree = D ∧ (degreeSupport Q D).card = (degreeSupport R D).card :=
      ⟨R, hR0, hRrel, hRD, rfl⟩
    have hmin : Nat.find hN ≤ (degreeSupport R D).card := Nat.find_min' hN hRmem
    have hQM' : (degreeSupport Q D).card = Nat.find hN := hQM
    have hQdegD : Q.totalDegree = D := hQD
    have hRdegD : R.totalDegree = D := hRD
    rw [hQdegD]
    exact hQM' ▸ hmin

end Kubota
end FormalDerivativeSchanuel
