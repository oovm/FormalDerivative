import FormalDerivativeParity.Problems.F3KloostermanEuler

/-!
# 块36：Kloosterman 权重的全体首一多项式权重和

用户裁定（2026-12-08）的线性层收尾第一步：机器化"权重和纤维论证"。
对 $\mathbb F_3$ 上全体首一 $m$ 次、常数项非零的多项式求 Kloosterman 权重和

$$W_m=\sum_{\substack{f\ \text{首一},\ \deg f=m,\ f(0)\ne0}} w(f),\qquad
w(f)=\psi\bigl(-a_{m-1}-a_1a_0^{-1}\bigr),$$

结论：$W_1=-1$、$W_2=3$、$W_m=0$（$m\ge3$）。

$m\ge3$ 时次首项 $a_{m-1}$ 与一次项 $a_1$ 是不同系数：固定其余系数、
对 $a_{m-1}$ 求和即得 $\psi(-c)\sum_s\psi(-s)=0$。
$m=2$ 时 $a_0=1$ 的纤维给出 $\sum_{a_1}\psi(a_1)=0$，$a_0=2$ 的纤维
给出 $\sum_{a_1}\psi(0)=3$。$m=1$ 时两个权重为 $\omega,\omega^2$，和为 $-1$。
-/

open Polynomial

set_option linter.style.haveILetI false

namespace FormalDerivativeParity

/-- 系数向量 $v:\mathrm{Fin}\ m\to\mathbb F_3$ 对应的首一 $m$ 次多项式
$X^m+\sum_{i<m}v_iX^i$。 -/
noncomputable def coeffsPoly (m : ℕ) (v : Fin m → ZMod 3) : (ZMod 3)[X] :=
  X ^ m + ∑ i : Fin m, C (v i) * X ^ (i : ℕ)

/-- 首一 $m$ 次、常数项非零多项式的系数参数化（$m\ge1$）。 -/
def monicNonzeroConst (m : ℕ) [NeZero m] : Finset (Fin m → ZMod 3) :=
  (Finset.univ : Finset (Fin m → ZMod 3)).filter (fun v => v ⟨0, NeZero.pos m⟩ ≠ 0)

/-- 全体首一 $m$ 次、常数项非零的多项式集合（$m\ge1$）。 -/
noncomputable def monicNonzeroConstPoly (m : ℕ) [NeZero m] : Finset ((ZMod 3)[X]) :=
  (monicNonzeroConst m).image (coeffsPoly m)

/-- 全体首一 $m$ 次（常数项非零）多项式的 Kloosterman 权重和 $W_m$。 -/
noncomputable def weightSumAll (m : ℕ) [NeZero m] : ℂ :=
  ∑ v ∈ monicNonzeroConst m, kloostermanWeight (coeffsPoly m v)

/-- $X^m+\sum_{i<m}v_iX^i$ 的次数为 $m$。 -/
private lemma natDegree_coeffsPoly (m : ℕ) [NeZero m] (v : Fin m → ZMod 3) :
    (coeffsPoly m v).natDegree = m := by
  unfold coeffsPoly
  have hsup : (∑ i : Fin m, C (v i) * X ^ (i : ℕ)).natDegree ≤ m - 1 := by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (natDegree_C_mul_X_pow_le (v i) (i : ℕ)).trans ?_
    have := i.isLt
    omega
  have hlt : (∑ i : Fin m, C (v i) * X ^ (i : ℕ)).natDegree <
      (X (R := ZMod 3) ^ m).natDegree := by
    rw [natDegree_X_pow]
    have h : 0 < m := NeZero.pos m
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

/-- 低次系数：$i<m$ 时 $(X^m+\sum_{j<m}v_jX^j).\mathrm{coeff}\ i=v_i$。 -/
private lemma coeff_coeffsPoly (m : ℕ) [NeZero m] (v : Fin m → ZMod 3)
    (i : ℕ) (hi : i < m) : (coeffsPoly m v).coeff i = v ⟨i, hi⟩ := by
  unfold coeffsPoly
  classical
  rw [coeff_add, coeff_X_pow, if_neg (by omega : ¬(i = m)), zero_add,
    AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_congr rfl (fun j _ => coeff_C_mul_X_pow (v j) (j : ℕ) i)]
  rw [show (∑ j : Fin m, (if i = (j : ℕ) then v j else 0 : ZMod 3)) =
        ∑ j : Fin m, (if (⟨i, hi⟩ : Fin m) = j then v j else 0) from
      Finset.sum_congr rfl fun j _ => if_congr (by simp [Fin.ext_iff]) rfl rfl,
    Finset.sum_ite_eq (Finset.univ : Finset (Fin m)) (⟨i, hi⟩ : Fin m) v,
    if_pos (Finset.mem_univ _)]

/-- 首一性：$\mathrm{coeffsPoly}\ m\ v$ 首一。 -/
private lemma monic_coeffsPoly (m : ℕ) [NeZero m] (v : Fin m → ZMod 3) :
    (coeffsPoly m v).Monic := by
  unfold Monic leadingCoeff
  rw [natDegree_coeffsPoly m v]
  have h : (coeffsPoly m v).coeff m = 1 := by
    unfold coeffsPoly
    classical
    rw [coeff_add, coeff_X_pow, if_pos rfl, AddMonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply,
      Finset.sum_congr rfl (fun j _ => coeff_C_mul_X_pow (v j) (j : ℕ) m)]
    have hsum : (∑ j : Fin m, (if m = (j : ℕ) then v j else 0 : ZMod 3)) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      split
      · exact absurd ‹m = (j : ℕ)› (by have := j.isLt; omega)
      · rfl
    rw [hsum, add_zero]
  rw [h]

/-- 集合刻画：$f\in\texttt{monicNonzeroConstPoly}\ m\iff f$ 首一、$m$ 次、常数项非零。 -/
theorem mem_monicNonzeroConstPoly {m : ℕ} [NeZero m] (f : (ZMod 3)[X]) :
    f ∈ monicNonzeroConstPoly m ↔ f.Monic ∧ f.natDegree = m ∧ f.coeff 0 ≠ 0 := by
  constructor
  · simp only [monicNonzeroConstPoly, monicNonzeroConst, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨v, hv, rfl⟩
    refine ⟨monic_coeffsPoly m v, natDegree_coeffsPoly m v, ?_⟩
    rw [coeff_coeffsPoly m v 0 (NeZero.pos m)]
    exact hv
  · simp only [monicNonzeroConstPoly, monicNonzeroConst, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨hmonic, hdeg, h0⟩
    set v : Fin m → ZMod 3 := fun i => f.coeff (i : ℕ) with hvdef
    refine ⟨v, ?_, ?_⟩
    · simpa [hvdef] using h0
    · symm
      refine Polynomial.ext fun i => ?_
      by_cases hi : (i : ℕ) < m
      · rw [coeff_coeffsPoly m v i hi]
      · have hge : m ≤ i := by omega
        rcases Nat.eq_or_lt_of_le hge with heq | hi'
        · have h1 : (coeffsPoly m v).coeff m = 1 := by
            have h := monic_coeffsPoly m v
            unfold Monic leadingCoeff at h
            rwa [natDegree_coeffsPoly m v] at h
          rw [← heq, h1]
          have h2 : f.coeff f.natDegree = 1 := hmonic
          rwa [hdeg] at h2
        · have hp : (coeffsPoly m v).coeff i = 0 := by
            unfold coeffsPoly
            rw [coeff_add, coeff_X_pow, if_neg (by omega : ¬(i = m)), zero_add,
              AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
              Finset.sum_congr rfl (fun j _ => coeff_C_mul_X_pow (v j) (j : ℕ) i)]
            refine Finset.sum_eq_zero (fun j _ => ?_)
            split
            · exact absurd ‹i = (j : ℕ)› (by have := j.isLt; omega)
            · rfl
          rw [hp]
          exact coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hi')

/-- 多项式集合上的等价写法：$W_m=\sum_f w(f)$。 -/
theorem weightSumAll_eq_poly_sum (m : ℕ) [NeZero m] :
    weightSumAll m = ∑ f ∈ monicNonzeroConstPoly m, kloostermanWeight f := by
  unfold weightSumAll monicNonzeroConstPoly monicNonzeroConst
  rw [Finset.sum_image]
  intro v _ w _ hvw
  refine _root_.funext fun i => ?_
  have := congrArg (fun p : (ZMod 3)[X] => p.coeff (i : ℕ)) hvw
  rwa [coeff_coeffsPoly, coeff_coeffsPoly] at this

/-- 权重在系数向量上的显式形式（$m\ge2$）。 -/
private lemma kloostermanWeight_coeffsPoly (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (v : Fin m → ZMod 3) :
    kloostermanWeight (coeffsPoly m v) =
      psi (-(v ⟨m - 1, Nat.sub_lt (NeZero.pos m) (by omega)⟩) -
        v ⟨1, by omega⟩ * (v ⟨0, NeZero.pos m⟩)⁻¹) := by
  unfold kloostermanWeight
  rw [natDegree_coeffsPoly m v,
    coeff_coeffsPoly m v (m - 1) (Nat.sub_lt (NeZero.pos m) (by omega)),
    coeff_coeffsPoly m v 1 (by omega), coeff_coeffsPoly m v 0 (NeZero.pos m)]

/-- 权重在 $m=1$ 时的显式形式：$w(X+C a)=\psi(-a-a^{-1})$。 -/
private lemma kloostermanWeight_coeffsPoly_one (v : Fin 1 → ZMod 3) :
    kloostermanWeight (coeffsPoly 1 v) = psi (-(v ⟨0, Nat.zero_lt_one⟩) -
      (v ⟨0, Nat.zero_lt_one⟩)⁻¹) := by
  unfold kloostermanWeight
  rw [natDegree_coeffsPoly 1 v]
  have hc1 : (coeffsPoly 1 v).coeff 1 = (1 : ZMod 3) := by
    unfold coeffsPoly
    rw [coeff_add, coeff_X_pow, if_pos rfl, AddMonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply,
      Finset.sum_congr rfl (fun j _ => coeff_C_mul_X_pow (v j) (j : ℕ) 1)]
    have hsum : (∑ j : Fin 1, (if 1 = (j : ℕ) then v j else 0 : ZMod 3)) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      split
      · exact absurd ‹1 = (j : ℕ)› (by have := j.isLt; omega)
      · rfl
    rw [hsum, add_zero]
  rw [coeff_coeffsPoly 1 v 0 Nat.zero_lt_one, hc1, one_mul]

/-- $\mathbb F_3$ 上 $\psi$ 的负指标和仍为零。 -/
private lemma psi_sum_univ_neg : ∑ a : ZMod 3, psi (-a) = 0 := by
  have h : (∑ a : ZMod 3, psi (-a)) = ∑ a : ZMod 3, psi a := by
    refine (Finset.sum_bij' (fun (a : ZMod 3) _ => -a) (fun a _ => -a)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => rfl)).symm
  rw [h, psi_sum_univ]

/-- 剥去最后一个坐标的逆映射。 -/
private def peelLastFun (n : ℕ) (p : ZMod 3 × (Fin n → ZMod 3)) : Fin (n + 1) → ZMod 3 :=
  fun i => if h : (i : ℕ) = n then p.1 else p.2 ⟨i, by
    have := i.isLt
    omega⟩

/-- 剥去最后一个坐标：$(\mathrm{Fin}\ (n+1)\to\mathbb F_3)\simeq\mathbb F_3\times(\mathrm{Fin}\ n\to\mathbb F_3)$。 -/
private def peelLast (n : ℕ) : (Fin (n + 1) → ZMod 3) ≃ ZMod 3 × (Fin n → ZMod 3) where
  toFun v := (v ⟨n, Nat.lt_succ_self n⟩, fun i => v (Fin.castSucc i))
  invFun := peelLastFun n
  left_inv := by
    intro v
    funext i
    show peelLastFun n (v ⟨n, Nat.lt_succ_self n⟩, fun i => v (Fin.castSucc i)) i = v i
    unfold peelLastFun
    by_cases h : (i : ℕ) = n
    · rw [dif_pos h]
      exact congrArg v (Fin.eq_of_val_eq h).symm
    · rw [dif_neg h]
      rfl
  right_inv := by
    intro p
    cases p with
    | mk s u =>
      show (peelLastFun n ⟨s, u⟩ ⟨n, Nat.lt_succ_self n⟩,
          fun i => peelLastFun n ⟨s, u⟩ (Fin.castSucc i)) = (s, u)
      rw [Prod.mk.injEq]
      refine And.intro ?_ (funext fun i => ?_)
      · unfold peelLastFun
        rw [dif_pos (show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val = n from rfl)]
      · unfold peelLastFun
        have hne : (Fin.castSucc i : ℕ) ≠ n := by
          have h2 : (Fin.castSucc i : ℕ) = i.val := rfl
          rw [h2]
          have := i.isLt
          omega
        rw [dif_neg hne]
        rfl

private lemma peelLast_symm_last (n : ℕ) (s : ZMod 3) (u : Fin n → ZMod 3) :
    (peelLast n).symm ⟨s, u⟩ ⟨n, Nat.lt_succ_self n⟩ = s := by
  show peelLastFun n ⟨s, u⟩ ⟨n, Nat.lt_succ_self n⟩ = s
  unfold peelLastFun
  rw [dif_pos (show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val = n from rfl)]

private lemma peelLast_symm_lt (n : ℕ) (s : ZMod 3) (u : Fin n → ZMod 3)
    (i : ℕ) (hi : i < n) :
    (peelLast n).symm ⟨s, u⟩ ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n)⟩ = u ⟨i, hi⟩ := by
  show peelLastFun n ⟨s, u⟩ ⟨i, _⟩ = u ⟨i, hi⟩
  unfold peelLastFun
  rw [dif_neg (by intro hh; simp at hh; omega)]

section WeightSums

/-- **$m\ge3$ 的权重和为零**：次首项系数可独立变化。 -/
theorem weightSum_eq_zero (n : ℕ) (hn : 2 ≤ n) : weightSumAll (n + 1) = 0 := by
  have h0n : (0 : ℕ) < n + 1 := by omega
  have h1n : (1 : ℕ) < n + 1 := by omega
  have h0n' : (0 : ℕ) < n := by omega
  have h1n' : (1 : ℕ) < n := by omega
  unfold weightSumAll monicNonzeroConst
  have hbi : (∑ v ∈ (Finset.univ : Finset (Fin (n + 1) → ZMod 3)).filter
        (fun v => v ⟨0, h0n⟩ ≠ 0), kloostermanWeight (coeffsPoly (n + 1) v))
      = ∑ p ∈ (Finset.univ : Finset (ZMod 3)) ×ˢ
          ((Finset.univ : Finset (Fin n → ZMod 3)).filter (fun u => u ⟨0, h0n'⟩ ≠ 0)),
          kloostermanWeight (coeffsPoly (n + 1) ((peelLast n).symm p)) := by
    refine (Finset.sum_bij' (fun p _ => (peelLast n).symm p) (fun v _ => peelLast n v)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro p hp
      obtain ⟨s, u⟩ := p
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      show ((peelLast n).symm ⟨s, u⟩) ⟨0, h0n⟩ ≠ 0
      rw [peelLast_symm_lt n s u 0 h0n']
      exact hp
    · intro v hv
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hv
    · intro p _
      exact Equiv.apply_symm_apply (peelLast n) p
    · intro v _
      exact Equiv.symm_apply_apply (peelLast n) v
    · intro p _
      rfl
  rw [hbi, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Finset.mem_filter] at hu
  simp only [Finset.mem_univ, true_and] at hu
  have h1 : (∑ s : ZMod 3, kloostermanWeight (coeffsPoly (n + 1) ((peelLast n).symm ⟨s, u⟩))) =
      ∑ s : ZMod 3, psi (-s) * psi (-(u ⟨1, h1n'⟩ * (u ⟨0, h0n'⟩)⁻¹)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [kloostermanWeight_coeffsPoly (n + 1) (by omega : (2 : ℕ) ≤ n + 1)]
    have hl : ((peelLast n).symm ⟨s, u⟩) ⟨n + 1 - 1, Nat.sub_lt (by omega) (by omega)⟩ = s :=
      peelLast_symm_last n s u
    have h1v : ((peelLast n).symm ⟨s, u⟩) ⟨1, h1n⟩ = u ⟨1, h1n'⟩ :=
      peelLast_symm_lt n s u 1 h1n'
    have h0v : ((peelLast n).symm ⟨s, u⟩) ⟨0, h0n⟩ = u ⟨0, h0n'⟩ :=
      peelLast_symm_lt n s u 0 h0n'
    rw [hl, h1v, h0v]
    rw [show (-s) - u ⟨1, h1n'⟩ * (u ⟨0, h0n'⟩)⁻¹ = (-s) + (-(u ⟨1, h1n'⟩ * (u ⟨0, h0n'⟩)⁻¹)) from
      sub_eq_add_neg _ _, psi_add]
  rw [h1, ← Finset.sum_mul, psi_sum_univ_neg, zero_mul]

/-- **一次权重和**：$W_1=-1$（两个权重 $\omega,\omega^2$）。 -/
theorem weightSum_deg_one : weightSumAll 1 = -1 := by
  unfold weightSumAll monicNonzeroConst
  have hbi : (∑ v ∈ (Finset.univ : Finset (Fin 1 → ZMod 3)).filter
        (fun v => v ⟨0, Nat.zero_lt_one⟩ ≠ 0), kloostermanWeight (coeffsPoly 1 v))
      = ∑ a ∈ ({1, 2} : Finset (ZMod 3)), kloostermanWeight (coeffsPoly 1 (fun _ => a)) := by
    refine (Finset.sum_bij' (fun (a : ZMod 3) _ => fun _ => a)
      (fun v _ => v ⟨0, Nat.zero_lt_one⟩) ?_ ?_ ?_ ?_ ?_).symm
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases ha with rfl | rfl <;> decide
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hv' : v ⟨0, Nat.zero_lt_one⟩ ≠ 0 := (Finset.mem_filter.mp hv).2
      rcases zmod3_eq_zero_one_two (v ⟨0, Nat.zero_lt_one⟩) with h | h | h
      · exact absurd h hv'
      · left; exact h
      · right; exact h
    · intro a _
      rfl
    · intro v _
      funext i
      fin_cases i <;> rfl
    · intro v _
      exact congrArg (fun u => kloostermanWeight (coeffsPoly 1 u))
        (by funext i; fin_cases i; rfl)
  rw [hbi, Finset.sum_pair (show (1 : ZMod 3) ≠ 2 by decide)]
  have h1 : kloostermanWeight (coeffsPoly 1 (fun _ => (1 : ZMod 3))) = omega3 := by
    rw [kloostermanWeight_coeffsPoly_one]
    rw [inv_one, zmod3_neg_one_eq_two]
    have hsub : (2 : ZMod 3) - 1 = (1 : ZMod 3) := by decide
    rw [hsub, psi_one]
  have h2 : kloostermanWeight (coeffsPoly 1 (fun _ => (2 : ZMod 3))) = omega3 ^ 2 := by
    rw [kloostermanWeight_coeffsPoly_one]
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    have hinv : (2 : ZMod 3)⁻¹ = (2 : ZMod 3) := inv_eq_of_mul_eq_one_right h22
    rw [zmod3_neg_two_eq_one, hinv]
    have hsub : (1 : ZMod 3) - 2 = (2 : ZMod 3) := by decide
    rw [hsub, psi_two]
  rw [h1, h2]
  have hsum : omega3 ^ 2 + omega3 + 1 = (0 : ℂ) := by
    have h : (omega3 - 1) * (omega3 ^ 2 + omega3 + 1) = omega3 ^ 3 - 1 := by ring
    rw [omega3_pow_three, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero_of_ne omega3_ne_one)
  linear_combination hsum - 1

/-- **二次权重和**：$W_2=3$（$a_0=1$ 纤维相消、$a_0=2$ 纤维恒为 $1$）。 -/
theorem weightSum_deg_two : weightSumAll 2 = 3 := by
  unfold weightSumAll monicNonzeroConst
  have hbi : (∑ v ∈ (Finset.univ : Finset (Fin 2 → ZMod 3)).filter
        (fun v => v ⟨0, Nat.zero_lt_two⟩ ≠ 0), kloostermanWeight (coeffsPoly 2 v))
      = ∑ p ∈ ({1, 2} : Finset (ZMod 3)) ×ˢ (Finset.univ : Finset (ZMod 3)),
          kloostermanWeight (coeffsPoly 2 (fun i => if i = 0 then p.1 else p.2)) := by
    refine (Finset.sum_bij' (fun p _ => fun i => if i = 0 then p.1 else p.2)
      (fun v _ => (v ⟨0, Nat.zero_lt_two⟩, v ⟨1, Nat.one_lt_two⟩)) ?_ ?_ ?_ ?_ ?_).symm
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp ⊢
      show (if (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 then p.1 else p.2) ≠ 0
      rw [if_pos (show (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 from rfl)]
      rcases hp with h | h
      · rw [h]; decide
      · rw [h]; decide
    · intro v hv
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hv ⊢
      rcases zmod3_eq_zero_one_two (v ⟨0, Nat.zero_lt_two⟩) with h | h | h
      · exact absurd h hv
      · left; exact h
      · right; exact h
    · intro p _
      cases p with
      | mk a b =>
        simp
    · intro v _
      funext i
      fin_cases i <;> simp
    · intro v _
      rfl
  rw [hbi, Finset.sum_product]
  have h1 : ∑ b : ZMod 3,
      kloostermanWeight (coeffsPoly 2 (fun i => if i = 0 then (1 : ZMod 3) else b)) = 0 := by
    refine (Finset.sum_congr rfl fun b _ => ?_).trans psi_sum_univ
    rw [kloostermanWeight_coeffsPoly 2 (by norm_num : (2 : ℕ) ≤ 2)]
    show psi ((-b : ZMod 3) - b * (1 : ZMod 3)⁻¹) = psi b
    rw [inv_one, mul_one]
    exact congrArg psi (by fin_cases b <;> rfl)
  have h2 : ∑ b : ZMod 3,
      kloostermanWeight (coeffsPoly 2 (fun i => if i = 0 then (2 : ZMod 3) else b)) = 3 := by
    classical
    have hb : ∀ b : ZMod 3,
        kloostermanWeight (coeffsPoly 2 (fun i => if i = 0 then (2 : ZMod 3) else b)) =
          (1 : ℂ) := by
      intro b
      rw [kloostermanWeight_coeffsPoly 2 (by norm_num : (2 : ℕ) ≤ 2)]
      show psi ((-b : ZMod 3) - b * (2 : ZMod 3)⁻¹) = 1
      have h22 : (2 : ZMod 3) * 2 = 1 := by decide
      rw [inv_eq_of_mul_eq_one_right h22]
      rw [show (-b : ZMod 3) - b * 2 = 0 by fin_cases b <;> rfl]
      exact psi_zero
    rw [Finset.sum_congr rfl (fun b _ => hb b)]
    rw [Finset.sum_const, Finset.card_univ]
    norm_num
  rw [Finset.sum_pair (show (1 : ZMod 3) ≠ 2 by decide), h1, h2]
  norm_num

end WeightSums

-- 公理审计
#print axioms weightSum_eq_zero
#print axioms weightSum_deg_one
#print axioms weightSum_deg_two
#print axioms mem_monicNonzeroConstPoly
#print axioms weightSumAll_eq_poly_sum

end FormalDerivativeParity
