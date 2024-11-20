import FormalDerivativeRiemann.StepanovBaseline
import FormalDerivativeRiemann.HasseLocalBranch
import Mathlib.FieldTheory.Finite.Basic

/-!
# Frobenius/切线构造：固定比例的仿射点数界

对 `Q=|F|`、`h=(Q+1)/2`，定义

`P(X) = 2(M(X)^h - M(X)) - M'(X)(X^Q - X)`。

本文件证明：

* `P ≠ 0`，`deg P = 3h`；
* 每个仿射点纤维满足 `#fiber(a) ≤ mult_a(P)`；
* 因此 `2 #C_aff(F) ≤ 3(Q+1)`，即 `#C_aff(F) ≤ 2Q-3-Q/4`（`Q≥25`）。

这是 Frobenius 固定点 + 一阶形式求导 + 次数预算的路线，不依赖 Hasse–Weil。
-/

namespace FormalDerivativeRiemann

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 5]

/-- `Q = |F|`。 -/
noncomputable def Qcard : ℕ := Fintype.card F

/-- `h = (Q+1)/2`。 -/
noncomputable def hHalf : ℕ := (Qcard (F := F) + 1) / 2

/-- `2h = Q+1`。 -/
theorem two_mul_hHalf : 2 * hHalf (F := F) = Qcard (F := F) + 1 := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card (K := F) 5
  have hodd : Odd (Qcard (F := F)) := by
    unfold Qcard
    rw [hn]
    exact Odd.pow (by norm_num : Odd 5)
  rcases hodd with ⟨k, hk⟩
  unfold hHalf
  omega

/-- Frobenius/切线多项式。 -/
noncomputable def Ptangent : F[X] :=
  2 * ((M2P (F := F)) ^ hHalf (F := F) - M2P) -
    derivative (M2P (F := F)) * (X ^ Qcard (F := F) - X)

/-- `M'` 的次数不超过 `2`。 -/
theorem natDegree_derivative_M2P_le :
    (derivative (M2P (F := F))).natDegree ≤ 2 := by
  have h : (M2P (F := F)).natDegree = 3 := natDegree_M2P
  calc (derivative (M2P (F := F))).natDegree
      ≤ (M2P (F := F)).natDegree - 1 := natDegree_derivative_le _
    _ ≤ 2 := by omega

/-- `X^Q - X` 的次数为 `Q`。 -/
theorem natDegree_X_pow_sub_X :
    (X ^ Qcard (F := F) - X : F[X]).natDegree = Qcard (F := F) := by
  have hQ : 2 ≤ Qcard (F := F) := by
    have h5 : 5 ≤ Qcard (F := F) := by
      obtain ⟨n, hp, hn⟩ := FiniteField.card (K := F) 5
      unfold Qcard
      rw [hn]
      have hn1 : 1 ≤ (n : ℕ) := n.pos
      calc 5 = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ (n : ℕ) := Nat.pow_le_pow_right (by norm_num) n.pos
    omega
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · rw [natDegree_X_pow]
  · rw [natDegree_X_pow, natDegree_X]
    omega

/-- `Ptangent` 的次数为 `3h`。 -/
theorem Ptangent_natDegree : (Ptangent (F := F)).natDegree = 3 * hHalf (F := F) := by
  have h2h := two_mul_hHalf (F := F)
  have hQ5 : 5 ≤ Qcard (F := F) := by
    obtain ⟨n, hp, hn⟩ := FiniteField.card (K := F) 5
    unfold Qcard
    rw [hn]
    have hn1 : 1 ≤ (n : ℕ) := n.pos
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ (n : ℕ) := by gcongr
  have hA : (2 * (M2P (F := F)) ^ hHalf (F := F)).natDegree =
      3 * hHalf (F := F) := by
    rw [show (2 : F[X]) = C 2 from (C_ofNat 2).symm]
    rw [natDegree_C_mul_of_isUnit
      (isUnit_iff_ne_zero.mpr (two_ne_zero_hasse (F := F)))]
    rw [Monic.natDegree_pow (monic_M2P (F := F)) (hHalf (F := F))]
    rw [natDegree_M2P (F := F)]
    omega
  have hB : (2 * M2P (F := F) +
      derivative (M2P (F := F)) * (X ^ Qcard (F := F) - X)).natDegree <
      3 * hHalf (F := F) := by
    have h1 : (2 * M2P (F := F) : F[X]).natDegree ≤ 3 := by
      rw [show (2 : F[X]) = C 2 from (C_ofNat 2).symm]
      rw [natDegree_C_mul_of_isUnit
        (isUnit_iff_ne_zero.mpr (two_ne_zero_hasse (F := F)))]
      exact le_of_eq (natDegree_M2P (F := F))
    have h2 : (derivative (M2P (F := F)) * (X ^ Qcard (F := F) - X)).natDegree ≤
        2 + Qcard (F := F) := by
      calc (derivative (M2P (F := F)) * (X ^ Qcard (F := F) - X)).natDegree
          ≤ (derivative (M2P (F := F))).natDegree +
              (X ^ Qcard (F := F) - X : F[X]).natDegree := natDegree_mul_le
        _ ≤ 2 + Qcard (F := F) := by
            gcongr
            · exact natDegree_derivative_M2P_le (F := F)
            · exact le_of_eq (natDegree_X_pow_sub_X (F := F))
    have hmax : (2 * M2P (F := F) +
        derivative (M2P (F := F)) * (X ^ Qcard (F := F) - X)).natDegree ≤
        max 3 (2 + Qcard (F := F)) :=
      (natDegree_add_le _ _).trans (max_le_max h1 h2)
    have hmax' : max 3 (2 + Qcard (F := F)) = 2 + Qcard (F := F) := by
      apply max_eq_right
      omega
    have hle : (2 * M2P (F := F) +
        derivative (M2P (F := F)) * (X ^ Qcard (F := F) - X)).natDegree ≤
        2 + Qcard (F := F) := hmax.trans (le_of_eq hmax')
    omega
  rw [show Ptangent (F := F) =
      2 * (M2P (F := F)) ^ hHalf (F := F) -
        (2 * M2P (F := F) +
          derivative (M2P (F := F)) * (X ^ Qcard (F := F) - X)) by
    unfold Ptangent
    ring]
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hA]; exact hB), hA]

/-- `Ptangent` 非零。 -/
theorem Ptangent_ne_zero : (Ptangent (F := F)) ≠ 0 := by
  intro h
  have hdeg := Ptangent_natDegree (F := F)
  rw [h] at hdeg
  have h2h := two_mul_hHalf (F := F)
  have hQ5 : 5 ≤ Qcard (F := F) := by
    obtain ⟨n, hp, hn⟩ := FiniteField.card (K := F) 5
    unfold Qcard
    rw [hn]
    have hn1 : 1 ≤ (n : ℕ) := n.pos
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ (n : ℕ) := by gcongr
  simp at hdeg
  omega

/-- `Q` 在特征 `5` 中为零。 -/
theorem Qcard_cast_zero : ((Qcard (F := F) : ℕ) : F) = 0 := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card (K := F) 5
  unfold Qcard
  rw [hn]
  rw [Nat.cast_pow]
  have h5 : ((5 : ℕ) : F) = 0 := by
    rw [CharP.cast_eq_zero_iff F 5 5]
  rw [h5]
  exact zero_pow n.pos.ne'

/-- 平方纤维上的 `P(a)=0`。 -/
theorem Ptangent_eval_eq_zero_of_square {a b : F}
    (hb : b ^ 2 = (M2P (F := F)).eval a) (hbne : b ≠ 0) :
    (Ptangent (F := F)).eval a = 0 := by
  have hQa : a ^ Qcard (F := F) = a := by
    simpa [Qcard] using FiniteField.pow_card a
  have hMh : ((M2P (F := F)).eval a) ^ hHalf (F := F) =
      (M2P (F := F)).eval a := by
    rw [← hb, ← pow_mul, two_mul_hHalf (F := F), pow_succ]
    rw [show b ^ Qcard (F := F) = b by
      simpa [Qcard] using FiniteField.pow_card b]
    simpa [pow_two] using hb
  unfold Ptangent
  simp [hMh, hQa]

/-- `P'(a)` 的闭式。 -/
theorem Ptangent_derivative_eval (a : F) :
    (Ptangent (F := F)).derivative.eval a =
      (((M2P (F := F)).eval a) ^ (hHalf (F := F) - 1) - 1) *
        (derivative (M2P (F := F))).eval a := by
  have hQa : a ^ Qcard (F := F) = a := by
    simpa [Qcard] using FiniteField.pow_card a
  have hQ0 : ((Qcard (F := F) : ℕ) : F) = 0 := Qcard_cast_zero (F := F)
  have h2h : 2 * hHalf (F := F) = Qcard (F := F) + 1 := two_mul_hHalf (F := F)
  have h2hF : (2 : F) * (hHalf (F := F) : F) = 1 := by
    have := congrArg (fun n : ℕ => (n : F)) h2h
    push_cast at this
    rw [hQ0] at this
    simpa using this
  have h2hF' : (hHalf (F := F) : F) * 2 = 1 := by
    rw [mul_comm, h2hF]
  have hderiv2 : derivative (2 : F[X]) = 0 := by
    rw [show (2 : F[X]) = C 2 from (C_ofNat 2).symm, derivative_C]
  unfold Ptangent
  simp only [hderiv2, derivative_sub, derivative_mul, derivative_pow, derivative_X_pow,
    derivative_X, derivative_natCast, derivative_C, eval_sub, eval_add, eval_mul,
    eval_pow, eval_X, eval_C, eval_natCast, eval_ofNat, eval_zero, eval_one]
  rw [hQa, hQ0]
  -- 目标只剩 `M(a)`、`M'(a)` 与 `h`
  ring_nf
  rw [show (M2P (F := F)).eval a ^ (hHalf (F := F) - 1) *
        (hHalf (F := F) : F) * (derivative (M2P (F := F))).eval a * 2 =
      (M2P (F := F)).eval a ^ (hHalf (F := F) - 1) *
        (derivative (M2P (F := F))).eval a *
          ((hHalf (F := F) : F) * 2) by ring]
  rw [h2hF']
  ring

/-- `M'` 的取值等于一阶 Hasse 系数。 -/
theorem derivative_M2P_eval_eq_hcoeff (a : F) :
    (derivative (M2P (F := F))).eval a = hcoeff (M2P (F := F)) a 1 := by
  rw [hcoeff, hasseDeriv_one]

/-- 平方纤维上的 `P'(a)=0`。 -/
theorem Ptangent_derivative_eval_eq_zero_of_square {a b : F}
    (hb : b ^ 2 = (M2P (F := F)).eval a) (hbne : b ≠ 0) :
    (Ptangent (F := F)).derivative.eval a = 0 := by
  rw [Ptangent_derivative_eval]
  have h2h := two_mul_hHalf (F := F)
  have hh : 1 ≤ hHalf (F := F) := by omega
  have hQ : Qcard (F := F) ≥ 1 := by
    have h5 : 5 ≤ Qcard (F := F) := by
      obtain ⟨n, hp, hn⟩ := FiniteField.card (K := F) 5
      unfold Qcard
      rw [hn]
      calc 5 = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ (n : ℕ) := Nat.pow_le_pow_right (by norm_num) n.pos
    omega
  have hMh : ((M2P (F := F)).eval a) ^ (hHalf (F := F) - 1) = 1 := by
    rw [← hb, ← pow_mul]
    have h2 : 2 * (hHalf (F := F) - 1) = Qcard (F := F) - 1 := by omega
    rw [h2]
    simpa [Qcard] using FiniteField.pow_card_sub_one_eq_one b hbne
  rw [hMh]
  ring

/-- 分支点上的 `P(a)=0`。 -/
theorem Ptangent_eval_eq_zero_of_root {a : F}
    (hM : (M2P (F := F)).eval a = 0) :
    (Ptangent (F := F)).eval a = 0 := by
  have hQa : a ^ Qcard (F := F) = a := by
    simpa [Qcard] using FiniteField.pow_card a
  have hh : hHalf (F := F) ≠ 0 := by
    have h2h := two_mul_hHalf (F := F)
    intro h0
    rw [h0, mul_zero] at h2h
    have h5 : 5 ≤ Qcard (F := F) := by
      obtain ⟨n, hp, hn⟩ := FiniteField.card (K := F) 5
      unfold Qcard
      rw [hn]
      calc 5 = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ (n : ℕ) := Nat.pow_le_pow_right (by norm_num) n.pos
    omega
  unfold Ptangent
  simp [hM, hQa, zero_pow hh]

/-- 分支点上的 `P'(a)≠0`。 -/
theorem Ptangent_derivative_eval_ne_zero_of_root {a : F}
    (hM : (M2P (F := F)).eval a = 0) :
    (Ptangent (F := F)).derivative.eval a ≠ 0 := by
  have ha : a ∈ roots2 (F := F) := by
    rw [roots2]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hM' : a * (a - 1) * (a - 2) = 0 := by simpa [M2P] using hM
    rcases mul_eq_zero.mp hM' with h | h
    · rcases mul_eq_zero.mp h with h1 | h1
      · left; exact h1
      · right; left; linear_combination h1
    · right; right; linear_combination h
  have hM' : (derivative (M2P (F := F))).eval a ≠ 0 := by
    rw [derivative_M2P_eval_eq_hcoeff]
    exact M_hasse_one_ne_zero_of_mem_roots ha
  rw [Ptangent_derivative_eval]
  have hpow : ((M2P (F := F)).eval a) ^ (hHalf (F := F) - 1) = 0 := by
    rw [hM]
    apply zero_pow
    have h2h := two_mul_hHalf (F := F)
    have h5 : 5 ≤ Qcard (F := F) := by
      obtain ⟨n, hp, hn⟩ := FiniteField.card (K := F) 5
      unfold Qcard
      rw [hn]
      calc 5 = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ (n : ℕ) := Nat.pow_le_pow_right (by norm_num) n.pos
    omega
  rw [hpow]
  simpa using neg_ne_zero.mpr hM'

/-- 一阶导数为零给出二重根。 -/
theorem sq_dvd_of_eval_eq_zero_of_derivative_eval_eq_zero {p : F[X]} {a : F}
    (h0 : p.eval a = 0) (h1 : p.derivative.eval a = 0) :
    (X - C a) ^ 2 ∣ p := by
  rcases dvd_iff_isRoot.mpr h0 with ⟨q, rfl⟩
  have hq : q.eval a = 0 := by
    have hder : derivative ((X - C a) * q) = q + (X - C a) * derivative q := by
      rw [derivative_mul, derivative_X_sub_C, one_mul]
    rw [hder] at h1
    simpa using h1
  rcases dvd_iff_isRoot.mpr hq with ⟨r, rfl⟩
  exact ⟨r, by ring⟩

/-- 完整纤维 `{b | b²=M(a)}`。 -/
noncomputable def fiberAll (a : F) : Finset F :=
  Finset.univ.filter (fun b => b ^ 2 = (M2P (F := F)).eval a)

/-- 每个纤维点数不超过 `P` 在 `a` 的根重数。 -/
theorem fiberAll_card_le_mult (a : F) :
    (fiberAll (F := F) a).card ≤ (Ptangent (F := F)).rootMultiplicity a := by
  classical
  by_cases hfib : ∃ b : F, b ^ 2 = (M2P (F := F)).eval a
  · rcases hfib with ⟨b, hb⟩
    by_cases hb0 : b = 0
    · -- 分支点：纤维只有一个点
      have hM : (M2P (F := F)).eval a = 0 := by rw [← hb, hb0]; simp
      have hsingle : fiberAll (F := F) a = {0} := by
        apply Finset.ext
        intro c
        rw [fiberAll, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hc⟩
          have hc0 : c ^ 2 = 0 := by rw [hc, hM]
          have hc' : c * c = 0 := by simpa [pow_two] using hc0
          exact mul_self_eq_zero.mp hc'
        · intro hc
          subst hc
          simp [hM]
      rw [hsingle, Finset.card_singleton]
      have hP0 : (Ptangent (F := F)).eval a = 0 := Ptangent_eval_eq_zero_of_root hM
      have hdvd : (X - C a : F[X]) ∣ Ptangent (F := F) :=
        dvd_iff_isRoot.mpr (by simpa [IsRoot] using hP0)
      have h1 : 1 ≤ (Ptangent (F := F)).rootMultiplicity a := by
        rw [le_rootMultiplicity_iff (Ptangent_ne_zero (F := F))]
        simpa using hdvd
      simpa using h1
    · -- 非分支点：纤维有两个点
      have hsingle : fiberAll (F := F) a = {b, -b} := by
        apply Finset.ext
        intro c
        rw [fiberAll, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hc⟩
          have hsq : c ^ 2 = b ^ 2 := by rw [hc, hb]
          rcases (sq_eq_sq_iff_eq_or_eq_neg c b).mp hsq with h | h
          · left; exact h
          · right; exact h
        · rintro (rfl | rfl)
          · simp [hb]
          · simp [hb]
      have hbne : b ≠ 0 := hb0
      have hP0 : (Ptangent (F := F)).eval a = 0 :=
        Ptangent_eval_eq_zero_of_square hb hbne
      have hP1 : (Ptangent (F := F)).derivative.eval a = 0 :=
        Ptangent_derivative_eval_eq_zero_of_square hb hbne
      have hdvd : (X - C a : F[X]) ^ 2 ∣ Ptangent (F := F) :=
        sq_dvd_of_eval_eq_zero_of_derivative_eval_eq_zero hP0 hP1
      have h2 : 2 ≤ (Ptangent (F := F)).rootMultiplicity a :=
        (le_rootMultiplicity_iff (Ptangent_ne_zero (F := F))).mpr hdvd
      rw [hsingle]
      have hbne_neg : b ≠ -b := by
        intro h
        have h2b : (2 : F) * b = 0 := by linear_combination h
        exact (mul_ne_zero (two_ne_zero_hasse (F := F)) hb0) h2b
      have hcard : ({b, -b} : Finset F).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simpa using hbne_neg),
          Finset.card_singleton]
      rw [hcard]
      exact h2
  · -- 非平方纤维为空
    have hempty : fiberAll (F := F) a = ∅ := by
      ext b
      rw [fiberAll, Finset.mem_filter]
      constructor
      · rintro ⟨_, hb⟩
        exact False.elim (hfib ⟨b, hb⟩)
      · intro h
        simp at h
    rw [hempty]
    simp

/-- 仿射点数等于完整纤维点数之和。 -/
theorem affine_card_eq_sum_fiberAll :
    Fintype.card (AffinePointP (F := F)) =
      ∑ a : F, (fiberAll (F := F) a).card := by
  rw [affine_card_eq_sum_fiberZ]
  apply Finset.sum_congr rfl
  intro a _
  rw [fiberZ_Fbase]
  rfl

/-- **主定理**：`2 #C_aff(F) ≤ 3(|F|+1)`。 -/
theorem fixed_ratio_bound :
    2 * Fintype.card (AffinePointP (F := F)) ≤ 3 * (Fintype.card F + 1) := by
  rw [affine_card_eq_sum_fiberAll]
  have hle : (∑ a : F, (fiberAll (F := F) a).card) ≤
      ∑ a : F, (Ptangent (F := F)).rootMultiplicity a := by
    apply Finset.sum_le_sum
    intro a _
    exact fiberAll_card_le_mult a
  have hsum : (∑ a : F, (Ptangent (F := F)).rootMultiplicity a) ≤
      (Ptangent (F := F)).natDegree :=
    sum_rootMultiplicity_le_natDegree (Ptangent (F := F)) Finset.univ
  have hdeg : (Ptangent (F := F)).natDegree = 3 * hHalf (F := F) :=
    Ptangent_natDegree
  have hN : (∑ a : F, (fiberAll (F := F) a).card) ≤ 3 * hHalf (F := F) :=
    hle.trans (hsum.trans (le_of_eq hdeg))
  have h2h : 2 * hHalf (F := F) = Fintype.card F + 1 := by
    simpa [Qcard] using two_mul_hHalf (F := F)
  calc 2 * (∑ a : F, (fiberAll (F := F) a).card)
      ≤ 2 * (3 * hHalf (F := F)) := Nat.mul_le_mul_left 2 hN
    _ = 3 * (2 * hHalf (F := F)) := by ring
    _ = 3 * (Fintype.card F + 1) := by rw [h2h]

/-- **固定比例推论**：`Q=|F|≥25` 时 `#C_aff(F) ≤ 2Q-3-Q/4`。 -/
theorem fixed_ratio_bound_quarter {Q : ℕ} (hQ : Q = Fintype.card F) (hQ25 : 25 ≤ Q) :
    Fintype.card (AffinePointP (F := F)) ≤ 2 * Q - 3 - Q / 4 := by
  have hmain := fixed_ratio_bound (F := F)
  rw [← hQ] at hmain
  set q4 := Q / 4 with hq4def
  have hq4 : 4 * q4 ≤ Q := by
    rw [hq4def, mul_comm]
    exact Nat.div_mul_le_self Q 4
  have h2M : 3 * Q + 3 ≤ 2 * (2 * Q - 3 - q4) := by omega
  omega

end FormalDerivativeRiemann
