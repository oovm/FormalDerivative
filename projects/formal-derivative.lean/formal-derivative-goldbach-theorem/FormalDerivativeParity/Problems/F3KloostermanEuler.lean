import FormalDerivativeParity.Problems.F3LinearClosure
import FormalDerivativeParity.Problems.F3FrobeniusOrbit
import FormalDerivativeParity.Problems.MonicDegreeFintype

/-!
# 线性层收尾：Kloosterman 权重与极小多项式纤维

用户裁定（2026-12-08）给线性层的最后一项任务：证明对每个首一不可约
$P\ne T$、$e=\deg P\mid n$，$P$ 的全部根对 Kloosterman 和
$K_n=\sum_{t\ne0}\psi(\operatorname{Tr}_n(t+t^{-1}))$ 的总贡献恰为
$e\,w(P)^{n/e}$，其中权重按**底域一次**施加：
$$w(P)=\psi\!\Bigl(\sum_{\alpha:\,P(\alpha)=0}(\alpha+\alpha^{-1})\Bigr)
=\psi\bigl(-a_{e-1}-a_1/a_0\bigr),\qquad P=\textstyle\sum a_iT^i .$$

要点：
* 根和 $-a_{e-1}$、逆根和 $-a_1/a_0$ 都已在 $\mathbb F_3$ 中，只施加一次
  $\psi$（若再对三次扩域取迹会乘以 $3$、把所有权重算成 $1$——这正是被纠正的计算）；
* 塔式 $\operatorname{Tr}_n(t)=\frac ne\operatorname{Tr}_e(t)$ 给出单根贡献
  $\psi(\operatorname{Tr}_n(t+t^{-1}))=w(\minpoly\,t)^{n/e}$；
* $\minpoly$ 纤维恰为 Frobenius 轨道，基数 $e$，故总贡献为 $e\,w(P)^{n/e}$。

由此接到 Euler 乘积
$\prod_P(1-w(P)z^{\deg P})^{-1}=\sum_f w(f)z^{\deg f}$（$w$ 完全乘性）。
纸面上"固定其余系数、变动次首项"给出 $m\ge3$ 全体首一 $m$ 次
（常数项非零）多项式的权重和为 $0$、一次二次为 $-1,3$，故乘积为
$1-z+3z^2$，进而 $K_n=K_{n-1}-3K_{n-2}$、$|K_n|\le2\cdot3^{n/2}$。
权重和纤维论证的机器化、幂级数层与
`card_linearBadUnion_lt_of_kloosterman` 去假设**尚未**在本模块完成。
-/

open Polynomial

set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace FormalDerivativeParity

attribute [local instance] Classical.propDecidable

private abbrev L3 (n : ℕ) := FiniteField.Extension (ZMod 3) 3 n

/-- **Kloosterman 权重**（底域一次施加）：
$w(P)=\psi(-a_{\deg P-1}-a_1a_0^{-1})$。
约定 $0^{-1}=0$，故定义对一切多项式全定义。 -/
noncomputable def kloostermanWeight (P : (ZMod 3)[X]) : ℂ :=
  psi (-(P.coeff (P.natDegree - 1)) - P.coeff 1 * (P.coeff 0)⁻¹)

/-- $\psi$ 把自然倍数变成幂：$\psi(m\cdot a)=\psi(a)^m$。 -/
private lemma psi_nsmul (m : ℕ) (a : ZMod 3) : psi (m • a) = psi a ^ m := by
  induction m with
  | zero => rw [zero_nsmul, pow_zero, psi_zero]
  | succ m ih => rw [add_nsmul, psi_add, ih, pow_succ, one_nsmul]

private lemma one_ne_zero_zmod3 : (1 : ZMod 3) ≠ 0 := by decide

/-- $\omega^2+\omega+1=0$（本模块自足版）。 -/
private lemma omega3_sum : omega3 ^ 2 + omega3 + 1 = (0 : ℂ) := by
  have h : (omega3 - 1) * (omega3 ^ 2 + omega3 + 1) = omega3 ^ 3 - 1 := by ring
  rw [omega3_pow_three, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero_of_ne omega3_ne_one)

section RootContribution

variable {n : ℕ} [NeZero n] [Fintype (L3 n)]

/-- $\mathbb F_{3^n}$ 的 $\mathbb F_3$-维数为 $n$。 -/
private lemma finrank_L3 (hn : 0 < n) :
    Module.finrank (ZMod 3) (L3 n) = n := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := n)
  simpa using this

/-- $T$ 在 $(\mathbb Z\mathrm{Mod}\ 3)[X]$ 中不是单位。 -/
private lemma not_isUnit_X : ¬ IsUnit ((X : (ZMod 3)[X])) := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_right_inv
  have := congrArg (eval 0) hv
  simp at this

/-- $\minpoly$ 的常数项非零（否则 $T\mid\minpoly$、不可约迫使 $\minpoly=T$、根为 $0$）。 -/
private lemma coeff_zero_minpoly_ne_zero (t : L3 n) (ht : t ≠ 0) :
    (minpoly (ZMod 3) t).coeff 0 ≠ 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hmonic : (minpoly (ZMod 3) t).Monic :=
    minpoly.monic (IsIntegral.of_finite (ZMod 3) t)
  have hirr : Irreducible (minpoly (ZMod 3) t) :=
    minpoly.irreducible (IsIntegral.of_finite (ZMod 3) t)
  intro h0
  obtain ⟨q, hq⟩ := X_dvd_iff.mpr h0
  rw [hq] at hirr
  have hnu : ¬ IsUnit (X : (ZMod 3)[X]) := not_isUnit_X
  rcases hirr.isUnit_or_isUnit (Eq.refl (X * q)) with hX | hq'
  · exact absurd hX hnu
  · have hnq : q.natDegree = 0 := by
      have hq0 : q ≠ 0 := hq'.ne_zero
      obtain ⟨v, hv⟩ := hq'.exists_right_inv
      have h1 := congrArg natDegree hv
      rw [natDegree_one, natDegree_mul hq0 (by
        intro hz
        rw [hz, mul_zero] at hv
        exact one_ne_zero hv.symm)] at h1
      omega
    have hc : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hnq
    rw [hc, mul_comm] at hq
    have hmonic' : (minpoly (ZMod 3) t).Monic := hmonic
    rw [hq, Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one] at hmonic'
    have hroot : aeval t (minpoly (ZMod 3) t) = 0 := minpoly.aeval (ZMod 3) t
    simp only [hq, hmonic', map_mul, map_one, Polynomial.aeval_X, one_mul] at hroot
    exact ht hroot

/-- 元素的极小多项式次数整除 $n$（用 $t^{3^n}=t$ 与不可约式整除 $X^{3^n}-X$ 的判据）。 -/
private lemma natDegree_minpoly_dvd (t : L3 n) :
    (minpoly (ZMod 3) t).natDegree ∣ n := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hirr : Irreducible (minpoly (ZMod 3) t) :=
    minpoly.irreducible (IsIntegral.of_finite (ZMod 3) t)
  have h3 : Nat.card (ZMod 3) = 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hcard : Nat.card (L3 n) = 3 ^ n := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3) (V := L3 n),
      finrank_L3 (Nat.pos_of_ne_zero (NeZero.ne n)), h3]
  have hfix : t ^ (3 ^ n) = t := by
    have h := FiniteField.pow_card t
    rwa [← Nat.card_eq_fintype_card, hcard] at h
  have hdvd : minpoly (ZMod 3) t ∣ (X : (ZMod 3)[X]) ^ (3 ^ n) - X := by
    refine minpoly.dvd (A := ZMod 3) (x := t) ?_
    rw [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
    exact hfix
  exact (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)).mpr
    (by rw [h3]; exact hdvd)

/-- $t\ne0$ 时 $\mathbb F_3(t^{-1})=\mathbb F_3(t)$。 -/
private lemma adjoin_inv_adjoin (t : L3 n) (ht : t ≠ 0) :
    IntermediateField.adjoin (ZMod 3) {t⁻¹} = IntermediateField.adjoin (ZMod 3) {t} := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
    (IntermediateField.adjoin_le_iff.mpr ?_)
  · rw [Set.singleton_subset_iff]
    exact IntermediateField.inv_mem _
      (IntermediateField.subset_adjoin (ZMod 3) {t} (Set.mem_singleton t))
  · rw [Set.singleton_subset_iff]
    have hmem : t⁻¹ ∈ IntermediateField.adjoin (ZMod 3) {t⁻¹} :=
      IntermediateField.subset_adjoin (ZMod 3) {t⁻¹} (Set.mem_singleton t⁻¹)
    have h2 : (t⁻¹)⁻¹ ∈ IntermediateField.adjoin (ZMod 3) {t⁻¹} :=
      IntermediateField.inv_mem _ hmem
    rw [inv_inv t] at h2
    exact h2

/-- 塔式维数：$\operatorname{finrank}_{\mathbb F_3(t)}\mathbb F_{3^n}=n/e$。 -/
private lemma finrank_tower (hn : 0 < n) (t : L3 n) :
    Module.finrank (IntermediateField.adjoin (ZMod 3) {t}) (L3 n) =
      n / (minpoly (ZMod 3) t).natDegree := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hbase : Module.finrank (ZMod 3) (L3 n) = n := finrank_L3 hn
  have hmid : Module.finrank (ZMod 3) (IntermediateField.adjoin (ZMod 3) {t}) =
      (minpoly (ZMod 3) t).natDegree :=
    IntermediateField.adjoin.finrank (IsIntegral.of_finite (ZMod 3) t)
  have hmul := Module.finrank_mul_finrank (F := ZMod 3)
    (K := IntermediateField.adjoin (ZMod 3) {t}) (A := L3 n)
  rw [hmid, hbase] at hmul
  have he0 : 0 < (minpoly (ZMod 3) t).natDegree := by
    rcases Nat.eq_zero_or_pos ((minpoly (ZMod 3) t).natDegree) with hz | hp
    · exfalso
      have hc : minpoly (ZMod 3) t = C ((minpoly (ZMod 3) t).coeff 0) :=
        eq_C_of_natDegree_eq_zero hz
      have hroot := minpoly.aeval (ZMod 3) t
      rw [hc, Polynomial.aeval_C] at hroot
      have h0 : (minpoly (ZMod 3) t).coeff 0 = 0 :=
        (algebraMap (ZMod 3) (L3 n)).injective
          (hroot.trans (map_zero (algebraMap (ZMod 3) (L3 n))).symm)
      have hm := minpoly.monic (IsIntegral.of_finite (ZMod 3) t)
      rw [hc, h0, Monic, leadingCoeff_C] at hm
      exact one_ne_zero_zmod3 hm.symm
    · exact hp
  have h2 : n = Module.finrank (IntermediateField.adjoin (ZMod 3) {t}) (L3 n) *
      (minpoly (ZMod 3) t).natDegree := by
    rw [Nat.mul_comm, hmul]
  exact (Nat.div_eq_of_eq_mul_left he0 h2).symm

/-- **塔式迹**：$\operatorname{Tr}_n(t)=\frac ne\cdot(-a_{e-1})$。 -/
private lemma trace_eq_nsmul (hn : 0 < n) (t : L3 n) :
    Algebra.trace (ZMod 3) (L3 n) t =
      ((n / (minpoly (ZMod 3) t).natDegree : ℕ) •
        (- (minpoly (ZMod 3) t).nextCoeff)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h := trace_eq_finrank_mul_minpoly_nextCoeff (K := ZMod 3) (L := L3 n) t
  rw [finrank_tower hn t] at h
  exact h.trans (nsmul_eq_mul _ _).symm

/-- $t\ne0$ 时 $\minpoly(t^{-1})$ 的次数仍为 $e$。 -/
private lemma natDegree_minpoly_inv (t : L3 n) (ht : t ≠ 0) :
    (minpoly (ZMod 3) t⁻¹).natDegree = (minpoly (ZMod 3) t).natDegree := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite (ZMod 3) t⁻¹),
    ← IntermediateField.adjoin.finrank (IsIntegral.of_finite (ZMod 3) t),
    adjoin_inv_adjoin t ht]

/-- **倒根极小多项式的次首项**：$\minpoly(t^{-1})$ 的 $T^{e-1}$ 系数为 $a_1/a_0$。
构造 $Q=\sum_{i\le e}(a_{e-i}a_0^{-1})T^i$：首一、$e$ 次、以 $t^{-1}$ 为根，
故 $Q=\minpoly(t^{-1})$。 -/
private lemma nextCoeff_minpoly_inv (t : L3 n) (ht : t ≠ 0) :
    (minpoly (ZMod 3) t⁻¹).nextCoeff =
      (minpoly (ZMod 3) t).coeff 1 * ((minpoly (ZMod 3) t).coeff 0)⁻¹ := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  set P := minpoly (ZMod 3) t with hPdef
  set e := P.natDegree with hedef
  have ha0 : P.coeff 0 ≠ 0 := coeff_zero_minpoly_ne_zero t ht
  have hmonic : P.Monic := minpoly.monic (IsIntegral.of_finite (ZMod 3) t)
  have he1 : 1 ≤ e := by
    have hroot : aeval t P = 0 := minpoly.aeval (ZMod 3) t
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · have hdn : P.natDegree = 0 := by rw [← hedef]; exact h0
      have hc : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdn
      rw [hc] at hroot
      simp only [aeval_C] at hroot
      have hc0 : P.coeff 0 ≠ 0 := by
        intro hz
        rw [hz] at hc
        exact hmonic.ne_zero (by rw [hc]; simp)
      exfalso
      rw [← map_zero (algebraMap (ZMod 3) (L3 n))] at hroot
      exact hc0 (RingHom.injective (algebraMap (ZMod 3) (L3 n)) hroot)
    · exact h0
  set Q : (ZMod 3)[X] :=
    ∑ i ∈ Finset.range (e + 1), C (P.coeff (e - i) * (P.coeff 0)⁻¹) * X ^ i with hQdef
  have hcoeffQ : ∀ i ∈ Finset.range (e + 1),
      Q.coeff i = P.coeff (e - i) * (P.coeff 0)⁻¹ := by
    intro i hi
    have h1 : Q.coeff i =
        ∑ j ∈ Finset.range (e + 1), (C (P.coeff (e - j) * (P.coeff 0)⁻¹) * X ^ j).coeff i := by
      rw [hQdef]
      simp
    rw [h1, Finset.sum_congr rfl (fun j _ => coeff_C_mul_X_pow _ j i)]
    rw [Finset.sum_ite_eq _ i (fun j => P.coeff (e - j) * (P.coeff 0)⁻¹), if_pos hi]
  have hce : Q.coeff e = 1 := by
    rw [hcoeffQ e (Finset.mem_range.mpr (by omega))]
    rw [show e - e = 0 by omega]
    exact mul_inv_cancel₀ ha0
  have hgt : ∀ i, e < i → Q.coeff i = 0 := by
    intro i hi
    have h1 : Q.coeff i =
        ∑ j ∈ Finset.range (e + 1), (C (P.coeff (e - j) * (P.coeff 0)⁻¹) * X ^ j).coeff i := by
      rw [hQdef]
      simp
    rw [h1, Finset.sum_eq_zero]
    intro j hj
    rw [coeff_C_mul_X_pow _ j i]
    split
    · exact absurd ‹i = j› (by
        rw [Finset.mem_range] at hj
        omega)
    · rfl
  have hQ0 : Q ≠ 0 := by
    intro hz
    rw [hz, coeff_zero] at hce
    exact one_ne_zero_zmod3 hce.symm
  have hdegQ : Q.natDegree = e := by
    have hdeg : Q.degree = (e : WithBot ℕ) :=
      degree_eq_of_le_of_coeff_ne_zero
        ((degree_le_iff_coeff_zero Q (e : WithBot ℕ)).mpr
          (fun m hm => hgt m (by exact_mod_cast hm)))
        (fun h => one_ne_zero_zmod3 (hce.symm.trans h))
    rw [degree_eq_natDegree hQ0] at hdeg
    exact_mod_cast hdeg
  have hmonicQ : Q.Monic := by
    show Q.coeff Q.natDegree = 1
    rw [hdegQ]
    exact hce
  have hrootQ : aeval (t⁻¹) Q = 0 := by
    have hte : t ^ e ≠ 0 := pow_ne_zero e ht
    have hsub : ∀ j ∈ Finset.range (e + 1),
        t ^ e * (t⁻¹) ^ j = t ^ (e - j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show (t⁻¹) ^ j = (t ^ j)⁻¹ by rw [inv_pow], ← div_eq_mul_inv]
      exact (pow_sub₀ t ht (by omega : j ≤ e)).symm
    have hstep : ∀ j ∈ Finset.range (e + 1),
        t ^ e * ((aeval (t⁻¹)) (C (P.coeff (e - j))) *
          (aeval (t⁻¹)) (C ((P.coeff 0)⁻¹)) * (t⁻¹) ^ j) =
          algebraMap (ZMod 3) (L3 n) ((P.coeff 0)⁻¹) *
            (algebraMap (ZMod 3) (L3 n) (P.coeff (e - j)) * t ^ (e - j)) := by
      intro j hj
      set a := (aeval (t⁻¹)) (C (P.coeff (e - j)))
      set b := (aeval (t⁻¹)) (C ((P.coeff 0)⁻¹))
      rw [show t ^ e * (a * b * (t⁻¹) ^ j) = a * b * (t ^ e * (t⁻¹) ^ j) from by ring]
      rw [hsub j hj]
      have ha : a = algebraMap (ZMod 3) (L3 n) (P.coeff (e - j)) :=
        Polynomial.aeval_C (t⁻¹) (P.coeff (e - j))
      have hb : b = algebraMap (ZMod 3) (L3 n) ((P.coeff 0)⁻¹) :=
        Polynomial.aeval_C (t⁻¹) ((P.coeff 0)⁻¹)
      rw [ha, hb]
      ring
    have hmul : t ^ e * aeval (t⁻¹) Q =
        algebraMap (ZMod 3) (L3 n) ((P.coeff 0)⁻¹) * aeval t P := by
      rw [hQdef, map_sum, Finset.mul_sum]
      simp only [map_mul, map_pow, Polynomial.aeval_X]
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum,
        show (∑ i ∈ Finset.range (e + 1),
            algebraMap (ZMod 3) (L3 n) (P.coeff (e - i)) * t ^ (e - i)) =
            ∑ i ∈ Finset.range (e + 1),
              algebraMap (ZMod 3) (L3 n) (P.coeff (e + 1 - 1 - i)) *
                t ^ (e + 1 - 1 - i) from
          Finset.sum_congr rfl (fun i _ => by rw [Nat.add_sub_cancel]),
        (Finset.sum_range_reflect
          (fun j => algebraMap (ZMod 3) (L3 n) (P.coeff j) * t ^ j) (e + 1))]
      have hP : (∑ j ∈ Finset.range (e + 1),
          algebraMap (ZMod 3) (L3 n) (P.coeff j) * t ^ j) = aeval t P := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, ← hedef]
      rw [hP]
    have hz : t ^ e * aeval (t⁻¹) Q = 0 := by
      rw [hmul, minpoly.aeval (ZMod 3) t, mul_zero]
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hte
    · exact h
  obtain ⟨q, hq⟩ := minpoly.dvd (A := ZMod 3) (x := t⁻¹) hrootQ
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hq
    exact hQ0 hq
  have hnq : q.natDegree = 0 := by
    have h1 := congrArg natDegree hq
    rw [hdegQ, natDegree_mul (minpoly.monic (IsIntegral.of_finite (ZMod 3) t⁻¹)).ne_zero hq0] at h1
    have h2 : (minpoly (ZMod 3) t⁻¹).natDegree = e := natDegree_minpoly_inv t ht
    rw [h2] at h1
    omega
  have hcq : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hnq
  have hqmonic : q.coeff 0 = 1 := by
    have h2 := hmonicQ.leadingCoeff
    rw [hq, leadingCoeff_mul,
      (minpoly.monic (IsIntegral.of_finite (ZMod 3) t⁻¹)).leadingCoeff, one_mul] at h2
    rw [hcq, leadingCoeff_C] at h2
    exact h2
  rw [hcq, hqmonic, C_1, mul_one] at hq
  have hnext : Q.nextCoeff = P.coeff 1 * (P.coeff 0)⁻¹ := by
    rw [nextCoeff, hdegQ, if_neg (by omega : e ≠ 0),
      hcoeffQ (e - 1) (Finset.mem_range.mpr (by omega)),
      show e - (e - 1) = 1 by omega]
  rw [← hq]
  exact hnext

/-- **单根贡献**：$\psi(\operatorname{Tr}_n(t+t^{-1}))=w(\minpoly\,t)^{n/e}$。 -/
theorem psi_trace_kloosterman_eq_weight_pow (hn : 0 < n) (t : L3 n) (ht : t ≠ 0) :
    psi (Algebra.trace (ZMod 3) (L3 n) (t + t⁻¹)) =
      kloostermanWeight (minpoly (ZMod 3) t) ^
        (n / (minpoly (ZMod 3) t).natDegree) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  set P := minpoly (ZMod 3) t with hPdef
  set e := P.natDegree with hedef
  have h1 := trace_eq_nsmul hn t
  have h2 := trace_eq_nsmul hn t⁻¹
  rw [natDegree_minpoly_inv t ht] at h2
  rw [nextCoeff_minpoly_inv t ht] at h2
  have he0 : e ≠ 0 := by
    intro hz
    have hc : P = C (P.coeff 0) :=
      eq_C_of_natDegree_eq_zero (by rw [← hedef]; exact hz)
    have hroot := minpoly.aeval (ZMod 3) t
    rw [← hPdef, hc, Polynomial.aeval_C] at hroot
    have hc0 : P.coeff 0 ≠ 0 := by
      intro h2'
      rw [h2'] at hc
      exact (minpoly.monic (IsIntegral.of_finite (ZMod 3) t)).ne_zero
        (by rw [← hPdef, hc]; simp)
    exact hc0
      ((algebraMap (ZMod 3) (L3 n)).injective
        (hroot.trans (map_zero (algebraMap (ZMod 3) (L3 n))).symm))
  have htr : Algebra.trace (ZMod 3) (L3 n) (t + t⁻¹) =
      ((n / e : ℕ) • (-(P.coeff (e - 1)) - P.coeff 1 * (P.coeff 0)⁻¹)) := by
    rw [map_add, h1, h2]
    simp only [hPdef, ← hedef]
    rw [← nsmul_add]
    rw [show (-P.nextCoeff) + (-(P.coeff 1 * (P.coeff 0)⁻¹)) =
        -(P.coeff (e - 1)) - P.coeff 1 * (P.coeff 0)⁻¹ from by
      rw [nextCoeff, ← hedef, if_neg he0]
      exact (sub_eq_add_neg _ _).symm]
  rw [htr, psi_nsmul]
  unfold kloostermanWeight
  rw [← hedef]

/-- 三次 Frobenius 与求值交换。 -/
private lemma aeval_cube {t : L3 n} (f : (ZMod 3)[X]) :
    aeval (t ^ 3) f = (aeval t f) ^ 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : CharP (L3 n) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (L3 n)).injective 3
  have h3 : ∀ a : ZMod 3, a ^ 3 = a := fun a => by
    have h : a ^ Fintype.card (ZMod 3) = a := FiniteField.pow_card a
    rw [ZMod.card] at h
    exact h
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [_root_.sum_pow_char]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_pow, ← map_pow, h3, ← pow_mul, ← pow_mul, Nat.mul_comm 3 e]

private lemma aeval_frobenius_pow (t : L3 n) (i : ℕ) :
    aeval (t ^ 3 ^ i) (minpoly (ZMod 3) t) = 0 := by
  induction i with
  | zero => simpa using minpoly.aeval (ZMod 3) t
  | succ i ih =>
      rw [pow_succ, pow_mul, aeval_cube, ih, zero_pow (by norm_num : (3 : ℕ) ≠ 0)]

private lemma minpoly_frobenius_pow (t : L3 n) (i : ℕ) :
    minpoly (ZMod 3) (t ^ 3 ^ i) = minpoly (ZMod 3) t :=
  (minpoly.eq_of_irreducible_of_monic
    (minpoly.irreducible (IsIntegral.of_finite (ZMod 3) t))
    (aeval_frobenius_pow t i)
    (minpoly.monic (IsIntegral.of_finite (ZMod 3) t))).symm

private lemma frobenius_pow_ne {t : L3 n} {i j : ℕ}
    (hi : i < (minpoly (ZMod 3) t).natDegree) (hj : j < (minpoly (ZMod 3) t).natDegree)
    (hij : i ≠ j) : t ^ 3 ^ i ≠ t ^ 3 ^ j := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h3 : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hinj := frobenius_orbit_injective
    (minpoly.irreducible (IsIntegral.of_finite (ZMod 3) t))
    (minpoly.monic (IsIntegral.of_finite (ZMod 3) t))
    (minpoly.aeval (ZMod 3) t)
  rw [h3] at hinj
  intro h
  have := hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
  exact hij (congrArg (fun x : Fin (minpoly (ZMod 3) t).natDegree => (x : ℕ)) this)

/-- 极小多项式在 $\mathbb F_{3^n}$ 上完全分裂为 Frobenius 轨道。 -/
private lemma map_minpoly_eq_prod_orbit_gen (t : L3 n) :
    (minpoly (ZMod 3) t).map (algebraMap (ZMod 3) (L3 n)) =
      ∏ i ∈ Finset.range (minpoly (ZMod 3) t).natDegree, (X - C (t ^ 3 ^ i)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  set e := (minpoly (ZMod 3) t).natDegree with hedef
  have hdistinct : ∀ i ∈ Finset.range e, ∀ j ∈ Finset.range e, i ≠ j →
      t ^ 3 ^ i ≠ t ^ 3 ^ j :=
    fun i hi j hj hij => frobenius_pow_ne (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj) hij
  have hmonic : ((minpoly (ZMod 3) t).map (algebraMap (ZMod 3) (L3 n))).Monic :=
    (minpoly.monic (IsIntegral.of_finite (ZMod 3) t)).map _
  have hnd : ((minpoly (ZMod 3) t).map (algebraMap (ZMod 3) (L3 n))).natDegree = e := by
    rw [(minpoly.monic (IsIntegral.of_finite (ZMod 3) t)).natDegree_map
      (algebraMap (ZMod 3) (L3 n)), hedef]
  have hdvd : (∏ i ∈ Finset.range e, (X - C (t ^ 3 ^ i))) ∣
      (minpoly (ZMod 3) t).map (algebraMap (ZMod 3) (L3 n)) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      exact isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero_of_ne (hdistinct i hi j hj hij)).isUnit
    · intro i hi
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      exact aeval_frobenius_pow t i
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) hmonic hdvd ?_
  rw [hnd, natDegree_finsetProd_X_sub_C_eq_card _ (fun i => t ^ 3 ^ i), Finset.card_range]

/-- $\minpoly$ 纤维恰为 Frobenius 轨道。 -/
private lemma fiber_eq_orbit_gen (t : L3 n) (ht : t ≠ 0) :
    ((Finset.univ : Finset (L3 n)).erase 0).filter
        (fun γ => minpoly (ZMod 3) γ = minpoly (ZMod 3) t) =
      (Finset.range (minpoly (ZMod 3) t).natDegree).image (fun i => t ^ 3 ^ i) := by
  apply Finset.ext
  intro γ
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hγ0, hmin⟩
    have hroot : ((minpoly (ZMod 3) t).map (algebraMap (ZMod 3) (L3 n))).eval γ = 0 := by
      rw [Polynomial.eval_map_algebraMap, ← hmin, minpoly.aeval (ZMod 3) γ]
    rw [map_minpoly_eq_prod_orbit_gen t] at hroot
    rw [Polynomial.eval_prod] at hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hroot
    rw [Finset.prod_eq_zero_iff] at hroot
    obtain ⟨i, hi, hz⟩ := hroot
    exact ⟨i, Finset.mem_range.mp hi, (sub_eq_zero.mp hz).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨pow_ne_zero (3 ^ i) ht, trivial⟩, minpoly_frobenius_pow t i⟩

private lemma card_orbit_gen (t : L3 n) :
    ((Finset.range (minpoly (ZMod 3) t).natDegree).image (fun i => t ^ 3 ^ i)).card =
      (minpoly (ZMod 3) t).natDegree := by
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_range]
  · intro i hi j hj h
    by_contra hne
    exact frobenius_pow_ne (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hne h

end RootContribution

/-- **总贡献**：首一不可约 $P=\minpoly\,t\ne T$、$e=\deg P\mid n$ 时，
$P$ 的全部根对 $K_n$ 的贡献为 $e\,w(P)^{n/e}$。 -/
theorem kloostermanSum_fiber_total {n : ℕ} [NeZero n] [Fintype (L3 n)] (hn : 0 < n)
    (t : L3 n) (ht : t ≠ 0) :
    ∑ γ ∈ ((Finset.univ : Finset (L3 n)).erase 0).filter
        (fun γ => minpoly (ZMod 3) γ = minpoly (ZMod 3) t),
      psi (Algebra.trace (ZMod 3) (L3 n) (γ + γ⁻¹)) =
    ((minpoly (ZMod 3) t).natDegree : ℂ) *
      kloostermanWeight (minpoly (ZMod 3) t) ^ (n / (minpoly (ZMod 3) t).natDegree) := by
  rw [fiber_eq_orbit_gen t ht]
  have hinj : Set.InjOn (fun i => t ^ 3 ^ i)
      (Finset.range (minpoly (ZMod 3) t).natDegree) := by
    intro i hi j hj h
    by_contra hne
    exact frobenius_pow_ne (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hne h
  have hconst : ∀ i ∈ Finset.range (minpoly (ZMod 3) t).natDegree,
      psi (Algebra.trace (ZMod 3) (L3 n) (t ^ 3 ^ i + (t ^ 3 ^ i)⁻¹)) =
        kloostermanWeight (minpoly (ZMod 3) t) ^
          (n / (minpoly (ZMod 3) t).natDegree) := by
    intro i hi
    have h := psi_trace_kloosterman_eq_weight_pow hn (t ^ 3 ^ i)
      (pow_ne_zero (3 ^ i) ht)
    rw [minpoly_frobenius_pow t i] at h
    exact h
  rw [Finset.sum_image hinj, Finset.sum_congr rfl hconst,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]


-- 公理审计
#print axioms kloostermanSum_fiber_total
#print axioms psi_trace_kloosterman_eq_weight_pow

end FormalDerivativeParity
