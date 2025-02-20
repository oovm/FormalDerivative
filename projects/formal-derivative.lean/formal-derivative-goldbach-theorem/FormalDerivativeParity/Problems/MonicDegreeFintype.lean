import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Extension

/-!
# 固定次数的首一多项式：有限的类型与计数

* `monicOfVec : (Fin n → R) → {p // p.Monic ∧ p.natDegree = n}`，前 `n` 个系数补首项；
* `monicDegreeEquiv` 把它做成等价，于是子类型有限，基数为 `q ^ n`；
* 下一步 `card_irreducible_mul_le`：`e * I(e) ≤ q ^ e`，误差界 `E` 的计数输入。
-/

namespace FormalDerivativeParity

open Polynomial

section MonicVec

variable (R : Type*) [Semiring R] [Nontrivial R]

/-- 前 `n` 个系数补上首项，得到 `n` 次首一多项式。 -/
noncomputable def monicOfVec (n : ℕ) (v : Fin n → R) : R[X] :=
  X ^ n + ((Polynomial.degreeLTEquiv R n).symm v : R[X])

/-- `monicOfVec` 的系数恢复：`i < n` 时第 `i` 个系数就是 `v i`。 -/
theorem coeff_monicOfVec {n : ℕ} (v : Fin n → R) (i : Fin n) :
    (monicOfVec R n v).coeff (i : ℕ) = v i := by
  have hS : ((Polynomial.degreeLTEquiv R n).symm v : R[X]).coeff (i : ℕ) = v i :=
    congrFun ((Polynomial.degreeLTEquiv R n).apply_symm_apply v) i
  rw [monicOfVec, coeff_add, coeff_X_pow, if_neg (by omega), zero_add]
  exact hS

/-- `monicOfVec` 的像确实在目标子类型里。 -/
theorem monicOfVec_mem (n : ℕ) (v : Fin n → R) :
    (monicOfVec R n v).Monic ∧ (monicOfVec R n v).natDegree = n := by
  rcases n with _ | m
  · have hS : ((Polynomial.degreeLTEquiv R 0).symm v : R[X]) = 0 := by
      have h := mem_degreeLT.mp ((Polynomial.degreeLTEquiv R 0).symm v).2
      simpa using h
    rw [monicOfVec, hS, add_zero, pow_zero]
    exact ⟨monic_one, natDegree_one⟩
  · have hdegS : ((Polynomial.degreeLTEquiv R (m + 1)).symm v : R[X]).degree <
        (((m + 1 : ℕ)) : WithBot ℕ) :=
      mem_degreeLT.mp ((Polynomial.degreeLTEquiv R (m + 1)).symm v).2
    have hnatS : ((Polynomial.degreeLTEquiv R (m + 1)).symm v : R[X]).natDegree < m + 1 := by
      rcases eq_or_ne ((Polynomial.degreeLTEquiv R (m + 1)).symm v : R[X]) 0 with h | h
      · simp [h]
      · rwa [natDegree_lt_iff_degree_lt h]
    have hmonic : (monicOfVec R (m + 1) v).Monic := by
      rw [monicOfVec]
      refine (monic_X_pow (m + 1)).add_of_left ?_
      rw [degree_X_pow]
      exact hdegS
    have hnat : (monicOfVec R (m + 1) v).natDegree = m + 1 := by
      rw [monicOfVec, natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]),
        natDegree_X_pow]
    exact ⟨hmonic, hnat⟩

end MonicVec

section MonicEquiv

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- 前 `n` 个系数与 `n` 次首一多项式之间的等价。 -/
noncomputable def monicDegreeEquiv (n : ℕ) :
    {p : R[X] // p.Monic ∧ p.natDegree = n} ≃ (Fin n → R) where
  toFun p i := p.1.coeff (i : ℕ)
  invFun v := ⟨monicOfVec R n v, monicOfVec_mem R n v⟩
  left_inv p := by
    obtain ⟨q, hm, hd⟩ := p
    apply Subtype.ext
    simp only []
    change monicOfVec R n (fun i : Fin n => q.coeff (i : ℕ)) = q
    have hdeg : (q - (X : R[X]) ^ n).degree < ((n : ℕ) : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm'
      rcases lt_or_eq_of_le hm' with hlt | rfl
      · rw [coeff_sub, coeff_X_pow, if_neg (by omega), sub_zero]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      · rw [coeff_sub, coeff_X_pow, if_pos rfl, ← hd, hm.coeff_natDegree]
        norm_num
    have hvec : (fun i : Fin n => q.coeff (i : ℕ)) =
        (fun i : Fin n => (q - (X : R[X]) ^ n).coeff (i : ℕ)) := by
      funext i
      rw [coeff_sub, coeff_X_pow, if_neg (by omega), sub_zero]
    have hS : ((Polynomial.degreeLTEquiv R n).symm (fun i : Fin n => q.coeff (i : ℕ)) : R[X]) =
        q - (X : R[X]) ^ n := by
      have h1 : (Polynomial.degreeLTEquiv R n) ⟨q - (X : R[X]) ^ n, mem_degreeLT.mpr hdeg⟩ =
          (fun i : Fin n => (q - (X : R[X]) ^ n).coeff (i : ℕ)) := rfl
      rw [← hvec] at h1
      have h2 : (Polynomial.degreeLTEquiv R n).symm (fun i : Fin n => q.coeff (i : ℕ)) =
          ⟨q - (X : R[X]) ^ n, mem_degreeLT.mpr hdeg⟩ := by
        rw [← h1, LinearEquiv.symm_apply_apply]
      exact congrArg Subtype.val h2
    unfold monicOfVec
    rw [hS]
    ring
  right_inv v := by
    funext i
    exact coeff_monicOfVec R v i

end MonicEquiv

section Finite

variable (R : Type*) [Fintype R] [CommRing R] [Nontrivial R]

/-- 固定次数首一多项式构成有限类型。 -/
noncomputable instance monicDegreeFintype (n : ℕ) :
    Fintype {p : R[X] // p.Monic ∧ p.natDegree = n} :=
  Fintype.ofEquiv (Fin n → R) (monicDegreeEquiv R n).symm

/-- 基数为 `q ^ n`。 -/
theorem card_monicDegree (n : ℕ) :
    Fintype.card {p : R[X] // p.Monic ∧ p.natDegree = n} = Fintype.card R ^ n := by
  rw [Fintype.card_congr (monicDegreeEquiv R n), Fintype.card_fun, Fintype.card_fin]

end Finite

section IrreducibleCount

open scoped BigOperators

/-- `ZMod 3` 上 `e` 次首一不可约多项式的个数。 -/
noncomputable def irredCount (e : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : {p : (ZMod 3)[X] // p.Monic ∧ p.natDegree = e} =>
    Irreducible p.1)).card

/-- 计数引理：`e * I(e) ≤ 3 ^ e`。
每个 `e` 次首一不可约多项式整除 `X ^ (3 ^ e) - X`；两两互素，故乘积整除；
比较次数即得。这是误差界 `E` 的计数输入。 -/
theorem irredCount_mul_le (e : ℕ) :
    e * irredCount e ≤ 3 ^ e := by
  classical
  rcases e with _ | e
  · simp
  set N : (ZMod 3)[X] := X ^ (3 ^ (e + 1)) - X with hN
  set S : Finset {p : (ZMod 3)[X] // p.Monic ∧ p.natDegree = e + 1} :=
    Finset.univ.filter (fun p => Irreducible p.1) with hS
  have hdvd : ∀ p ∈ S, p.1 ∣ N := by
    intro p hp
    have hirr : Irreducible p.1 := (Finset.mem_filter.mp hp).2
    have hdeg : p.1.natDegree = e + 1 := p.2.2
    have hd : p.1.natDegree ∣ (e + 1) := by rw [hdeg]
    have h := (Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (f := p.1) hirr
      (n := e + 1)).mp hd
    simpa [hN, Nat.card_eq_fintype_card, ZMod.card] using h
  have hpair : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → IsCoprime p.1 q.1 := by
    intro p hp q hq hpq
    have hp' : Irreducible p.1 := (Finset.mem_filter.mp hp).2
    have hq' : Irreducible q.1 := (Finset.mem_filter.mp hq).2
    rw [hp'.coprime_iff_not_dvd]
    intro hd
    exact hpq (Subtype.ext
      (eq_of_monic_of_associated p.2.1 q.2.1 (hp'.associated_of_dvd hq' hd)))
  have hprod : (∏ p ∈ S, p.1) ∣ N := by
    have key : ∀ T : Finset {p : (ZMod 3)[X] // p.Monic ∧ p.natDegree = e + 1},
        (∀ p ∈ T, p.1 ∣ N) →
        (∀ p ∈ T, ∀ q ∈ T, p ≠ q → IsCoprime p.1 q.1) →
        (∏ p ∈ T, p.1) ∣ N := by
      intro T
      induction T using Finset.induction with
      | empty =>
          intro _ _
          simp
      | insert a T ha ih =>
          intro hdiv hTpair
          have h1 : a.1 ∣ N := hdiv a (Finset.mem_insert_self a T)
          have h2 : (∏ p ∈ T, p.1) ∣ N :=
            ih (fun p hp => hdiv p (Finset.mem_insert_of_mem hp))
              (fun p hp q hq hpq =>
                hTpair p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) hpq)
          have hcop : IsCoprime a.1 (∏ p ∈ T, p.1) :=
            IsCoprime.prod_right (fun p hp =>
              hTpair a (Finset.mem_insert_self a T) p (Finset.mem_insert_of_mem hp)
                (by rintro h; exact ha (h.symm ▸ hp)))
          rw [Finset.prod_insert ha]
          exact hcop.mul_dvd h1 h2
    exact key S hdvd hpair
  have hdegprod : natDegree (∏ p ∈ S, p.1) = (e + 1) * S.card := by
    rw [natDegree_prod]
    · rw [Finset.sum_congr rfl (fun p _ => p.2.2), Finset.sum_const, smul_eq_mul,
        Nat.mul_comm]
    · intro p _
      exact p.2.1.ne_zero
  have hdegN : natDegree N = 3 ^ (e + 1) := by
    rw [hN]
    exact natDegree_X_pow_sub_X (Nat.one_lt_pow (n := e + 1) (by omega) (by norm_num))
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0] at hdegN
    rw [natDegree_zero] at hdegN
    exact pow_ne_zero _ (by norm_num) hdegN.symm
  have hle : natDegree (∏ p ∈ S, p.1) ≤ natDegree N :=
    natDegree_le_of_dvd hprod hN0
  rw [hdegprod, hdegN] at hle
  simpa [irredCount, hS] using hle

end IrreducibleCount

section ProperPowerCount

open scoped BigOperators

/-- 次数 `d` 的真素数幂（`L ^ j`，`j ≥ 2`）个数上界：
`Σ_{2 ≤ j ≤ d} I(d / j) ≤ d * 3 ^ (d / 2)`。
固定 `j` 时 `L ↦ L ^ j` 单射，故每个 `j` 至多贡献 `I(d / j)` 个；
再用 `I(e) * e ≤ 3 ^ e` 与 `d / j ≤ d / 2`。 -/
theorem properPowerCount_le (d : ℕ) :
    (∑ j ∈ Finset.Icc 2 d, irredCount (d / j)) ≤ d * 3 ^ (d / 2) := by
  classical
  have hterm : ∀ j ∈ Finset.Icc 2 d, irredCount (d / j) ≤ 3 ^ (d / 2) := by
    intro j hj
    obtain ⟨hj2, hjd⟩ := Finset.mem_Icc.mp hj
    have hpos : 0 < d / j :=
      Nat.div_pos hjd (by omega)
    have h1 : irredCount (d / j) * (d / j) ≤ 3 ^ (d / j) := by
      rw [Nat.mul_comm]
      exact irredCount_mul_le (d / j)
    have h2 : irredCount (d / j) ≤ irredCount (d / j) * (d / j) := by
      calc irredCount (d / j) = irredCount (d / j) * 1 := by ring
        _ ≤ irredCount (d / j) * (d / j) := Nat.mul_le_mul_left _ hpos
    have h3 : 3 ^ (d / j) ≤ 3 ^ (d / 2) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_left hj2 (by norm_num))
    calc irredCount (d / j) ≤ irredCount (d / j) * (d / j) := h2
      _ ≤ 3 ^ (d / j) := h1
      _ ≤ 3 ^ (d / 2) := h3
  calc (∑ j ∈ Finset.Icc 2 d, irredCount (d / j))
      ≤ ∑ j ∈ Finset.Icc 2 d, 3 ^ (d / 2) := Finset.sum_le_sum hterm
    _ = (Finset.Icc 2 d).card * 3 ^ (d / 2) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ d * 3 ^ (d / 2) := by
        apply Nat.mul_le_mul_right
        rw [Nat.card_Icc]
        omega

end ProperPowerCount

section Weight

/-- 素数幂权重：不可约取次数；真幂 `L ^ j`（`j ≥ 2`）取底层不可约因子的次数；其余为零。
这就是 `Λ` 在 `ZMod 3` 上的具体化，只保留误差界 `E` 需要的两条性质。 -/
noncomputable def ppWeight (f : (ZMod 3)[X]) : ℕ := by
  classical
  exact if Irreducible f then f.natDegree
    else if h : ∃ (L : (ZMod 3)[X]) (j : ℕ), Irreducible L ∧ 2 ≤ j ∧ f = L ^ j then
      (Classical.choose h).natDegree
    else 0

/-- 不可约时权重就是次数。 -/
theorem ppWeight_irreducible {f : (ZMod 3)[X]} (h : Irreducible f) :
    ppWeight f = f.natDegree := by
  classical
  unfold ppWeight
  rw [if_pos h]

/-- 既不可约也不是真幂时权重为零。 -/
theorem ppWeight_eq_zero {f : (ZMod 3)[X]} (h1 : ¬ Irreducible f)
    (h2 : ¬ ∃ (L : (ZMod 3)[X]) (j : ℕ), Irreducible L ∧ 2 ≤ j ∧ f = L ^ j) :
    ppWeight f = 0 := by
  classical
  unfold ppWeight
  rw [if_neg h1, dif_neg h2]

/-- 真幂的权重不超过次数的一半：`deg L ≤ deg (L ^ j) / 2`（`j ≥ 2`）。 -/
theorem ppWeight_le_half {f : (ZMod 3)[X]} (h1 : ¬ Irreducible f) :
    ppWeight f ≤ f.natDegree / 2 := by
  classical
  unfold ppWeight
  by_cases h2 : ∃ (L : (ZMod 3)[X]) (j : ℕ), Irreducible L ∧ 2 ≤ j ∧ f = L ^ j
  · rw [if_neg h1, dif_pos h2]
    set L := Classical.choose h2 with hL
    obtain ⟨j, _hirr, hj2, hf⟩ := Classical.choose_spec h2
    have hf' : f = L ^ j := by
      rw [hf, ← hL]
    have hdeg : L.natDegree * j = f.natDegree := by
      have h2' : (L ^ j).natDegree = j * L.natDegree := natDegree_pow L j
      rw [← hf'] at h2'
      rw [h2']
      exact Nat.mul_comm _ _
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    calc L.natDegree * 2 ≤ L.natDegree * j := Nat.mul_le_mul_left _ hj2
      _ = f.natDegree := hdeg
  · rw [if_neg h1, dif_neg h2]
    exact Nat.zero_le _

end Weight

section MonicNormalization

/-- 首一真幂可取首一底：`f` 首一、`f = L^j`、`L` 不可约时，
存在首一不可约 `L'` 使 `f = (L')^j`。
取 `L' = C (lc L)⁻¹ * L`；由 `f` 首一得 `lc(L)^j = 1`，故 `f = (L')^j`。 -/
theorem exists_monic_pow {f : (ZMod 3)[X]} (hf : f.Monic) {L : (ZMod 3)[X]} {j : ℕ}
    (hirr : Irreducible L) (hfL : f = L ^ j) :
    ∃ L' : (ZMod 3)[X], L'.Monic ∧ Irreducible L' ∧ f = L' ^ j := by
  classical
  have hL0 : L ≠ 0 := hirr.ne_zero
  set c : ZMod 3 := L.leadingCoeff with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact leadingCoeff_ne_zero.mpr hL0
  have hmonic : (C c⁻¹ * L).Monic := by
    show (C c⁻¹ * L).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C, hc, inv_mul_cancel₀ hc0]
  have hL_eq : L = C c * (C c⁻¹ * L) := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
  have hirr' : Irreducible (C c⁻¹ * L) := by
    have h1 : (C c⁻¹ * L) ∣ L := ⟨C c, by
      calc L = C c * (C c⁻¹ * L) := hL_eq
        _ = (C c⁻¹ * L) * C c := by ring⟩
    have h2 : L ∣ (C c⁻¹ * L) := ⟨C c⁻¹, by rw [mul_comm]⟩
    exact (associated_of_dvd_dvd h1 h2).irreducible_iff.mpr hirr
  refine ⟨C c⁻¹ * L, hmonic, hirr', ?_⟩
  have hpow : L ^ j = C (c ^ j) * (C c⁻¹ * L) ^ j := by
    conv_lhs => rw [hL_eq]
    rw [mul_pow, ← C_pow]
  have hc1 : c ^ j = 1 := by
    have hm : (C (c ^ j) * (C c⁻¹ * L) ^ j).Monic := by
      rw [← hpow, ← hfL]
      exact hf
    have h1 : (C (c ^ j) * (C c⁻¹ * L) ^ j).leadingCoeff = 1 := hm
    rw [leadingCoeff_mul, leadingCoeff_C, (hmonic.pow j).leadingCoeff, mul_one] at h1
    exact h1
  rw [hfL, hpow, hc1, C_1, one_mul]

end MonicNormalization

section ComplementDegree

/-- 减一个次数更小的多项式不改变次数：`natDegree (F - P) = natDegree F`。
首项没有被消掉，故不需要首一假设。 -/
theorem natDegree_sub_eq_left_of_natDegree_lt {F P : (ZMod 3)[X]}
    (h : P.natDegree < F.natDegree) :
    (F - P).natDegree = F.natDegree := by
  rw [sub_eq_add_neg]
  exact natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_neg])

/-- `n` 次目标与 `m` 次加数（`m < n`）的互补端仍是 `n` 次。 -/
theorem natDegree_sub_complement {F P : (ZMod 3)[X]} {m n : ℕ}
    (hFn : F.natDegree = n) (hP : P.natDegree = m) (hmn : m < n) :
    (F - P).natDegree = n := by
  rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), hFn]

/-- 互补端不可约时，其素数幂权重恰为 `n`：这是 `W` 与 `mn·R` 对上的那一半。 -/
theorem ppWeight_sub_of_irreducible {F P : (ZMod 3)[X]} {m n : ℕ}
    (hFn : F.natDegree = n) (hP : P.natDegree = m) (hmn : m < n)
    (hirr : Irreducible (F - P)) :
    ppWeight (F - P) = n := by
  rw [ppWeight_irreducible hirr, natDegree_sub_complement hFn hP hmn]

end ComplementDegree

section Counts

open scoped BigOperators

/-- `m` 次首一加数中，两端都不可约的个数 `R(F)`。 -/
noncomputable def polyRepCount (F : (ZMod 3)[X]) (m : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m} =>
    Irreducible P.1 ∧ Irreducible (F - P.1))).card

/-- 带素数幂权重的计数和 `W(F)`。 -/
noncomputable def polyWeightedCount (F : (ZMod 3)[X]) (m : ℕ) : ℕ :=
  ∑ P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m},
    ppWeight P.1 * ppWeight (F - P.1)

/-- 主不等式：`mn · R(F) ≤ W(F)`，即 `W − mn·R ≥ 0`。
逐点用 `ppWeight_irreducible` 与 `ppWeight_sub_of_irreducible`，
其余项由非负性给出。 -/
theorem polyRepCount_mul_le_weighted {F : (ZMod 3)[X]} {m n : ℕ}
    (hFn : F.natDegree = n) (hmn : m < n) :
    m * n * polyRepCount F m ≤ polyWeightedCount F m := by
  classical
  have hpoint : ∀ P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m},
      (if Irreducible P.1 ∧ Irreducible (F - P.1) then m * n else 0) ≤
        ppWeight P.1 * ppWeight (F - P.1) := by
    intro P
    by_cases h : Irreducible P.1 ∧ Irreducible (F - P.1)
    · rw [if_pos h]
      rw [ppWeight_irreducible h.1, P.2.2,
        ppWeight_sub_of_irreducible hFn P.2.2 hmn h.2]
    · rw [if_neg h]
      exact Nat.zero_le _
  have hsum : (∑ P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m},
      (if Irreducible P.1 ∧ Irreducible (F - P.1) then m * n else 0)) ≤
        polyWeightedCount F m :=
    Finset.sum_le_sum (fun P _ => hpoint P)
  have hleft : (∑ P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m},
      (if Irreducible P.1 ∧ Irreducible (F - P.1) then m * n else 0))
        = m * n * polyRepCount F m := by
    rw [polyRepCount, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm (m * n)]
  rw [← hleft]
  exact hsum

end Counts

section ErrorBound

open scoped BigOperators

/-- `d` 次首一真幂（`L ^ j`，`j ≥ 2`）的集合。 -/
noncomputable def properPowers (d : ℕ) :
    Finset {f : (ZMod 3)[X] // f.Monic ∧ f.natDegree = d} := by
  classical
  exact Finset.univ.filter (fun f =>
    ∃ (L : (ZMod 3)[X]) (j : ℕ), Irreducible L ∧ 2 ≤ j ∧ (f : (ZMod 3)[X]) = L ^ j)

/-- 权重不超过次数。 -/
theorem ppWeight_le_natDegree (f : (ZMod 3)[X]) : ppWeight f ≤ f.natDegree := by
  classical
  unfold ppWeight
  by_cases h1 : Irreducible f
  · rw [if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : ∃ (L : (ZMod 3)[X]) (j : ℕ), Irreducible L ∧ 2 ≤ j ∧ f = L ^ j
    · rw [dif_pos h2]
      set L := Classical.choose h2 with hL
      obtain ⟨j, _hirr, hj2, hf⟩ := Classical.choose_spec h2
      have hf' : f = L ^ j := by rw [hf, ← hL]
      have hdeg : L.natDegree * j = f.natDegree := by
        have h2' : (L ^ j).natDegree = j * L.natDegree := natDegree_pow L j
        rw [← hf'] at h2'
        rw [h2']
        exact Nat.mul_comm _ _
      rw [← hdeg]
      calc L.natDegree = L.natDegree * 1 := (Nat.mul_one _).symm
        _ ≤ L.natDegree * j := Nat.mul_le_mul_left _ (by omega)
    · rw [dif_neg h2]
      exact Nat.zero_le _

/-- 权重非零且不可约的 `d` 次多项式集合。 -/
noncomputable def badSet (d : ℕ) :
    Finset {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = d} := by
  classical
  exact Finset.univ.filter (fun P => ppWeight P.1 ≠ 0 ∧ ¬ Irreducible P.1)

/-- 权重非零且不可约的 `d` 次多项式都是真幂。 -/
theorem card_bad_le (d : ℕ) : (badSet d).card ≤ (properPowers d).card := by
  classical
  apply Finset.card_le_card
  intro P hP
  rw [badSet, Finset.mem_filter] at hP
  obtain ⟨-, hw0, hni⟩ := hP
  rw [properPowers, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  by_contra hwit
  exact hw0 (ppWeight_eq_zero hni hwit)

end ErrorBound

section ErrorInequality

open scoped BigOperators

/-- 互补端为真幂的 `m` 次加数集合。 -/
noncomputable def badQSet (F : (ZMod 3)[X]) (m : ℕ) :
    Finset {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m} := by
  classical
  exact Finset.univ.filter (fun P => ppWeight (F - P.1) ≠ 0 ∧ ¬ Irreducible (F - P.1))

/-- `P ↦ F - P` 把 `m` 次加数送到 `n` 次互补端，且是单射。 -/
theorem card_badQ_le {F : (ZMod 3)[X]} {m n : ℕ}
    (hF : F.Monic) (hFn : F.natDegree = n) (hmn : m < n) :
    (badQSet F m).card ≤ (properPowers n).card := by
  classical
  set e : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m} →
      {Q : (ZMod 3)[X] // Q.Monic ∧ Q.natDegree = n} :=
    fun P => ⟨F - P.1, hF.sub_of_left (by
      rw [degree_eq_natDegree hF.ne_zero, degree_eq_natDegree P.2.1.ne_zero, hFn, P.2.2]
      exact_mod_cast hmn), by
      rw [natDegree_sub_complement hFn P.2.2 hmn]⟩ with he
  have hinj : Function.Injective e := by
    intro P Q hPQ
    have h : F - P.1 = F - Q.1 := congrArg Subtype.val hPQ
    exact Subtype.ext (sub_right_injective h)
  have hmem : ∀ P ∈ badQSet F m, e P ∈ properPowers n := by
    intro P hP
    rw [badQSet, Finset.mem_filter] at hP
    obtain ⟨-, hw0, hni⟩ := hP
    rw [properPowers, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hwit
    exact hw0 (ppWeight_eq_zero hni hwit)
  calc (badQSet F m).card = ((badQSet F m).image e).card := by
        rw [Finset.card_image_of_injective]
        exact hinj
    _ ≤ (properPowers n).card := by
        apply Finset.card_le_card
        intro Q hQ
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
        exact hmem P hP

end ErrorInequality

section ErrorAssembly

open scoped BigOperators

/-- 误差上界：`E(F) = W - mn·R` 不超过两端真幂各自的贡献。 -/
theorem polyError_le {F : (ZMod 3)[X]} {m n : ℕ}
    (hF : F.Monic) (hFn : F.natDegree = n) (hmn : m < n) :
    polyWeightedCount F m - m * n * polyRepCount F m ≤
      (m / 2) * n * (badSet m).card + m * (n / 2) * (badQSet F m).card := by
  classical
  have hQdeg : ∀ P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m},
      (F - P.1).natDegree = n := fun P => natDegree_sub_complement hFn P.2.2 hmn
  -- 逐点三项界
  have hpoint : ∀ P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m},
      ppWeight P.1 * ppWeight (F - P.1) ≤
        (if Irreducible P.1 ∧ Irreducible (F - P.1) then m * n else 0) +
        (if ppWeight P.1 ≠ 0 ∧ ¬ Irreducible P.1 then (m / 2) * n else 0) +
        (if ppWeight (F - P.1) ≠ 0 ∧ ¬ Irreducible (F - P.1) then m * (n / 2) else 0) := by
    intro P
    have hwP : ppWeight P.1 ≤ m := by
      have := ppWeight_le_natDegree P.1
      rwa [P.2.2] at this
    have hwQ : ppWeight (F - P.1) ≤ n := by
      have := ppWeight_le_natDegree (F - P.1)
      rwa [hQdeg P] at this
    rcases eq_or_ne (ppWeight P.1) 0 with h0 | h0
    · rw [h0, zero_mul]
      exact Nat.zero_le _
    rcases eq_or_ne (ppWeight (F - P.1)) 0 with h1 | h1
    · rw [h1, mul_zero]
      exact Nat.zero_le _
    by_cases hP : Irreducible P.1
    · by_cases hQ : Irreducible (F - P.1)
      · rw [if_pos ⟨hP, hQ⟩, if_neg (by simp [hP]), if_neg (by simp [hQ])]
        rw [ppWeight_irreducible hP, P.2.2,
          ppWeight_sub_of_irreducible hFn P.2.2 hmn hQ]
        omega
      · rw [if_neg (by simp [hQ]), if_neg (by simp [hP]), if_pos ⟨h1, hQ⟩]
        have hq : ppWeight (F - P.1) ≤ n / 2 := by
          have := ppWeight_le_half hQ
          rwa [hQdeg P] at this
        calc ppWeight P.1 * ppWeight (F - P.1) ≤ m * (n / 2) := Nat.mul_le_mul hwP hq
          _ ≤ 0 + 0 + m * (n / 2) := by omega
    · by_cases hQ : Irreducible (F - P.1)
      · rw [if_neg (by simp [hP]), if_pos ⟨h0, hP⟩, if_neg (by simp [hQ])]
        have hp : ppWeight P.1 ≤ m / 2 := by
          have := ppWeight_le_half hP
          rwa [P.2.2] at this
        calc ppWeight P.1 * ppWeight (F - P.1) ≤ (m / 2) * n := Nat.mul_le_mul hp hwQ
          _ ≤ 0 + (m / 2) * n + 0 := by omega
      · rw [if_neg (by simp [hP]), if_pos ⟨h0, hP⟩, if_pos ⟨h1, hQ⟩]
        have hp : ppWeight P.1 ≤ m / 2 := by
          have := ppWeight_le_half hP
          rwa [P.2.2] at this
        have hq : ppWeight (F - P.1) ≤ n / 2 := by
          have := ppWeight_le_half hQ
          rwa [hQdeg P] at this
        calc ppWeight P.1 * ppWeight (F - P.1) ≤ (m / 2) * (n / 2) := Nat.mul_le_mul hp hq
          _ ≤ 0 + (m / 2) * n + m * (n / 2) := by
              have : (m / 2) * (n / 2) ≤ (m / 2) * n := Nat.mul_le_mul_left _ (by omega)
              omega
  have hsum1 : (∑ P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m},
      (if Irreducible P.1 ∧ Irreducible (F - P.1) then m * n else 0))
      = m * n * polyRepCount F m := by
    rw [polyRepCount, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm (m * n)]
  have hsum2 : (∑ P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m},
      (if ppWeight P.1 ≠ 0 ∧ ¬ Irreducible P.1 then (m / 2) * n else 0))
      = (m / 2) * n * (badSet m).card := by
    rw [badSet, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm ((m / 2) * n)]
  have hsum3 : (∑ P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m},
      (if ppWeight (F - P.1) ≠ 0 ∧ ¬ Irreducible (F - P.1) then m * (n / 2) else 0))
      = m * (n / 2) * (badQSet F m).card := by
    rw [badQSet, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm (m * (n / 2))]
  have hle : polyWeightedCount F m ≤
      m * n * polyRepCount F m + (m / 2) * n * (badSet m).card +
        m * (n / 2) * (badQSet F m).card := by
    calc polyWeightedCount F m
        = ∑ P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m},
            ppWeight P.1 * ppWeight (F - P.1) := rfl
      _ ≤ ∑ P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m},
            ((if Irreducible P.1 ∧ Irreducible (F - P.1) then m * n else 0) +
            (if ppWeight P.1 ≠ 0 ∧ ¬ Irreducible P.1 then (m / 2) * n else 0) +
            (if ppWeight (F - P.1) ≠ 0 ∧ ¬ Irreducible (F - P.1) then m * (n / 2) else 0)) :=
        Finset.sum_le_sum (fun P _ => hpoint P)
      _ = (∑ P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m},
            (if Irreducible P.1 ∧ Irreducible (F - P.1) then m * n else 0)) +
          (∑ P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m},
            (if ppWeight P.1 ≠ 0 ∧ ¬ Irreducible P.1 then (m / 2) * n else 0)) +
          (∑ P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m},
            (if ppWeight (F - P.1) ≠ 0 ∧ ¬ Irreducible (F - P.1) then m * (n / 2) else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = m * n * polyRepCount F m + (m / 2) * n * (badSet m).card +
            m * (n / 2) * (badQSet F m).card := by
        rw [hsum1, hsum2, hsum3]
  have hmono : m * n * polyRepCount F m ≤ polyWeightedCount F m :=
    polyRepCount_mul_le_weighted hFn hmn
  omega

end ErrorAssembly

section ProperPowerCard

open scoped BigOperators

/-- 真幂的见证：指数 `j ∈ [2, d]` 与首一不可约底 `L`（`deg L = d / j`）。 -/
abbrev PpWitness (d : ℕ) :=
  Σ j : {j : ℕ // j ∈ Finset.Icc 2 d},
    {L : (ZMod 3)[X] // L.Monic ∧ L.natDegree = d / (j : ℕ) ∧ Irreducible L}

/-- 每个首一真幂都有首一见证。 -/
theorem exists_witness {d : ℕ} {f : {f : (ZMod 3)[X] // f.Monic ∧ f.natDegree = d}}
    (hf : f ∈ properPowers d) :
    ∃ w : PpWitness d, (w.2.1 : (ZMod 3)[X]) ^ ((w.1 : ℕ)) = (f : (ZMod 3)[X]) := by
  classical
  rw [properPowers, Finset.mem_filter] at hf
  obtain ⟨-, L, j, hirr, hj2, hfL⟩ := hf
  obtain ⟨L', hL'm, hL'i, hf'⟩ := exists_monic_pow f.2.1 hirr hfL
  have hdeg : j * L'.natDegree = d := by
    rw [← f.2.2, hf', natDegree_pow]
  have hpos : 0 < L'.natDegree :=
    hL'm.natDegree_pos.mpr (by
      intro h1
      exact hL'i.not_isUnit (h1 ▸ isUnit_one))
  have hjle : j ≤ d := by
    rw [← hdeg]
    calc j = j * 1 := (Nat.mul_one j).symm
      _ ≤ j * L'.natDegree := Nat.mul_le_mul_left _ hpos
  have hdiv : d / j = L'.natDegree := by
    rw [← hdeg]
    exact Nat.mul_div_right L'.natDegree (by omega : 0 < j)
  exact ⟨⟨⟨j, by simp [Finset.mem_Icc, hj2, hjle]⟩, ⟨L', hL'm, hdiv.symm, hL'i⟩⟩, hf'.symm⟩

/-- 真幂个数不超过 `d · 3^{d/2}`：见证 `(j, L)` 落入按 `j` 分组的首一多项式盒子。 -/
theorem properPowers_card_le (d : ℕ) :
    (properPowers d).card ≤ d * 3 ^ (d / 2) := by
  classical
  let e : {f : {f : (ZMod 3)[X] // f.Monic ∧ f.natDegree = d} // f ∈ properPowers d} →
      (Σ _j : ℕ, (ZMod 3)[X]) :=
    fun f => Sigma.mk ((Classical.choose (exists_witness f.2)).1 : ℕ)
      ((Classical.choose (exists_witness f.2)).2.1)
  have hspec : ∀ f : {f : {f : (ZMod 3)[X] // f.Monic ∧ f.natDegree = d} // f ∈ properPowers d},
      (Classical.choose (exists_witness f.2)).2.1 ^
          ((Classical.choose (exists_witness f.2)).1 : ℕ) = (f.1 : (ZMod 3)[X]) :=
    fun f => Classical.choose_spec (exists_witness f.2)
  have hinj : Function.Injective e := by
    intro f g hfg
    have h1 : ((Classical.choose (exists_witness f.2)).1 : ℕ) =
        ((Classical.choose (exists_witness g.2)).1 : ℕ) := congrArg Sigma.fst hfg
    have h2 : (Classical.choose (exists_witness f.2)).2.1 =
        (Classical.choose (exists_witness g.2)).2.1 := congrArg Sigma.snd hfg
    have h : (f.1 : (ZMod 3)[X]) = (g.1 : (ZMod 3)[X]) := by
      calc (f.1 : (ZMod 3)[X]) = (Classical.choose (exists_witness f.2)).2.1 ^
            ((Classical.choose (exists_witness f.2)).1 : ℕ) := (hspec f).symm
        _ = (Classical.choose (exists_witness g.2)).2.1 ^
            ((Classical.choose (exists_witness f.2)).1 : ℕ) := by rw [h2]
        _ = (Classical.choose (exists_witness g.2)).2.1 ^
            ((Classical.choose (exists_witness g.2)).1 : ℕ) := by rw [h1]
        _ = (g.1 : (ZMod 3)[X]) := hspec g
    exact Subtype.ext (Subtype.ext h)
  set S : Finset (Σ _j : ℕ, (ZMod 3)[X]) :=
    (Finset.Icc 2 d).sigma (fun j =>
      (Finset.univ : Finset {L : (ZMod 3)[X] // L.Monic ∧ L.natDegree = d / j}).image
        (fun L => L.1)) with hS
  have hmem : ∀ f ∈ (properPowers d).attach, e f ∈ S := by
    intro f _
    obtain ⟨hLm, hLd, -⟩ := (Classical.choose (exists_witness f.2)).2.2
    have hjI : ((Classical.choose (exists_witness f.2)).1 : ℕ) ∈ Finset.Icc 2 d :=
      (Classical.choose (exists_witness f.2)).1.2
    refine Finset.mem_sigma.mpr ⟨hjI, ?_⟩
    refine Finset.mem_image.mpr
      ⟨⟨(Classical.choose (exists_witness f.2)).2.1, hLm, hLd⟩, Finset.mem_univ _, rfl⟩
  have h1 : (properPowers d).card = ((properPowers d).attach.image e).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have h2 : ((properPowers d).attach.image e).card ≤ S.card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
    exact hmem f hf
  have h3 : S.card ≤ d * 3 ^ (d / 2) := by
    rw [hS, Finset.card_sigma]
    calc ∑ j ∈ Finset.Icc 2 d,
          ((Finset.univ : Finset {L : (ZMod 3)[X] // L.Monic ∧ L.natDegree = d / j}).image
            (fun L => L.1)).card
        ≤ ∑ j ∈ Finset.Icc 2 d, 3 ^ (d / j) := by
          apply Finset.sum_le_sum
          intro j _
          calc ((Finset.univ : Finset {L : (ZMod 3)[X] // L.Monic ∧ L.natDegree = d / j}).image
                (fun L => L.1)).card
              ≤ (Finset.univ : Finset {L : (ZMod 3)[X] // L.Monic ∧ L.natDegree = d / j}).card :=
                Finset.card_image_le
            _ = 3 ^ (d / j) := by
                rw [Finset.card_univ, card_monicDegree, ZMod.card]
      _ ≤ ∑ _j ∈ Finset.Icc 2 d, 3 ^ (d / 2) := by
          apply Finset.sum_le_sum
          intro j hj
          exact Nat.pow_le_pow_right (by norm_num)
            (Nat.div_le_div_left (Finset.mem_Icc.mp hj).1 (by norm_num))
      _ = (Finset.Icc 2 d).card * 3 ^ (d / 2) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ d * 3 ^ (d / 2) := by
          apply Nat.mul_le_mul_right
          rw [Nat.card_Icc]
          omega
  omega

end ProperPowerCard

section CubicErrorBound

open scoped BigOperators

/-- 误差的数值上界：`E(F) ≤ 2·n³·3^{n/2}`（`m = n − 1`）。 -/
theorem polyError_le_cubic {F : (ZMod 3)[X]} {n : ℕ}
    (hF : F.Monic) (hFn : F.natDegree = n) (h : 2 ≤ n) :
    polyWeightedCount F (n - 1) - (n - 1) * n * polyRepCount F (n - 1) ≤
      2 * (n ^ 3 * 3 ^ (n / 2)) := by
  have hmn : n - 1 < n := by omega
  have hE := polyError_le (m := n - 1) (n := n) hF hFn hmn
  have hA : ((n - 1) / 2) * n * (badSet (n - 1)).card ≤
      ((n - 1) / 2) * n * ((n - 1) * 3 ^ ((n - 1) / 2)) :=
    Nat.mul_le_mul_left _ ((card_bad_le (n - 1)).trans (properPowers_card_le (n - 1)))
  have hB : (n - 1) * (n / 2) * (badQSet F (n - 1)).card ≤
      (n - 1) * (n / 2) * (n * 3 ^ (n / 2)) :=
    Nat.mul_le_mul_left _ ((card_badQ_le hF hFn hmn).trans (properPowers_card_le n))
  have hp : 3 ^ ((n - 1) / 2) ≤ 3 ^ (n / 2) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : ((n - 1) / 2) * n * ((n - 1) * 3 ^ ((n - 1) / 2)) ≤ n ^ 3 * 3 ^ (n / 2) := by
    have h4 : (n - 1) / 2 ≤ n := by omega
    have h5 : n - 1 ≤ n := by omega
    have h6 : ((n - 1) / 2) * n * (n - 1) ≤ n * n * n :=
      Nat.mul_le_mul (Nat.mul_le_mul h4 le_rfl) h5
    calc ((n - 1) / 2) * n * ((n - 1) * 3 ^ ((n - 1) / 2))
        = (((n - 1) / 2) * n * (n - 1)) * 3 ^ ((n - 1) / 2) := by ring
      _ ≤ (n * n * n) * 3 ^ (n / 2) := Nat.mul_le_mul h6 hp
      _ = n ^ 3 * 3 ^ (n / 2) := by ring
  have h4 : (n - 1) * (n / 2) * (n * 3 ^ (n / 2)) ≤ n ^ 3 * 3 ^ (n / 2) := by
    have h5 : n - 1 ≤ n := by omega
    have h6 : n / 2 ≤ n := by omega
    have h7 : (n - 1) * (n / 2) * n ≤ n * n * n :=
      Nat.mul_le_mul (Nat.mul_le_mul h5 h6) le_rfl
    calc (n - 1) * (n / 2) * (n * 3 ^ (n / 2))
        = ((n - 1) * (n / 2) * n) * 3 ^ (n / 2) := by ring
      _ ≤ (n * n * n) * 3 ^ (n / 2) := Nat.mul_le_mul h7 le_rfl
      _ = n ^ 3 * 3 ^ (n / 2) := by ring
  calc polyWeightedCount F (n - 1) - (n - 1) * n * polyRepCount F (n - 1)
      ≤ ((n - 1) / 2) * n * (badSet (n - 1)).card +
          (n - 1) * (n / 2) * (badQSet F (n - 1)).card := hE
    _ ≤ n ^ 3 * 3 ^ (n / 2) + n ^ 3 * 3 ^ (n / 2) :=
        Nat.add_le_add (hA.trans h3) (hB.trans h4)
    _ = 2 * (n ^ 3 * 3 ^ (n / 2)) := by ring

end CubicErrorBound

section PositivityCriterion

/-- 正性判据：若加权和超过误差界 `2n³3^{n/2}`，则至少有一个两端不可约的表示。 -/
theorem polyRepCount_pos_of_weighted {F : (ZMod 3)[X]} {n : ℕ}
    (hF : F.Monic) (hFn : F.natDegree = n) (h : 2 ≤ n)
    (hW : 2 * (n ^ 3 * 3 ^ (n / 2)) < polyWeightedCount F (n - 1)) :
    0 < polyRepCount F (n - 1) := by
  classical
  by_contra hR
  have hR0 : polyRepCount F (n - 1) = 0 := by omega
  have hmn : n - 1 < n := by omega
  have hmono : (n - 1) * n * polyRepCount F (n - 1) ≤ polyWeightedCount F (n - 1) :=
    polyRepCount_mul_le_weighted (m := n - 1) (n := n) hFn hmn
  have herr := polyError_le_cubic (F := F) (n := n) hF hFn h
  rw [hR0, Nat.mul_zero, Nat.sub_zero] at herr
  omega

end PositivityCriterion

section Supply

open scoped BigOperators

/-- 表示对 `(F, P)`：`F` 是 `n` 次首一目标，`P` 是 `m` 次首一加数，两端不可约。 -/
noncomputable def repPairSet (m n : ℕ) :
    Finset ({F : (ZMod 3)[X] // F.Monic ∧ F.natDegree = n} ×
      {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m}) := by
  classical
  exact Finset.univ.filter (fun x => Irreducible x.2.1 ∧ Irreducible (x.1.1 - x.2.1))

/-- 不可约对 `(P, Q)`：`P` 为 `m` 次、`Q` 为 `n` 次首一不可约。 -/
noncomputable def irredPairSet (m n : ℕ) :
    Finset ({P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m} ×
      {Q : (ZMod 3)[X] // Q.Monic ∧ Q.natDegree = n}) := by
  classical
  exact Finset.univ.filter (fun y => Irreducible y.1.1 ∧ Irreducible y.2.1)

/-- 双射 `(F, P) ↦ (P, F − P)`：表示对与不可约对基数相同。 -/
theorem card_repPairs_eq {m n : ℕ} (hmn : m < n) :
    (repPairSet m n).card = (irredPairSet m n).card := by
  classical
  unfold repPairSet irredPairSet
  refine Finset.card_bij
    (fun (x : {F : (ZMod 3)[X] // F.Monic ∧ F.natDegree = n} ×
        {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m}) _ =>
      (x.2, (⟨x.1.1 - x.2.1, x.1.2.1.sub_of_left (by
        rw [degree_eq_natDegree x.1.2.1.ne_zero, degree_eq_natDegree x.2.2.1.ne_zero,
          x.1.2.2, x.2.2.2]
        exact_mod_cast hmn),
        natDegree_sub_complement x.1.2.2 x.2.2.2 hmn⟩ :
        {Q : (ZMod 3)[X] // Q.Monic ∧ Q.natDegree = n}))) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, hx.2⟩
  · intro x _ y _ hxy
    have h1 : x.2 = y.2 := congrArg Prod.fst hxy
    have h3 : x.1.1 - x.2.1 = y.1.1 - y.2.1 := congrArg (fun z => (z.2 : (ZMod 3)[X])) hxy
    have h4 : x.1.1 = y.1.1 := by
      have hh : x.1.1 - x.2.1 + x.2.1 = y.1.1 - y.2.1 + y.2.1 := by rw [h3, h1]
      rwa [sub_add_cancel, sub_add_cancel] at hh
    exact Prod.ext (Subtype.ext h4) h1
  · intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨-, hPi, hQi⟩ := hy
    have hdeg : y.1.1.degree < y.2.1.degree := by
      rw [degree_eq_natDegree y.1.2.1.ne_zero, degree_eq_natDegree y.2.2.1.ne_zero,
        y.1.2.2, y.2.2.2]
      exact_mod_cast hmn
    have hmonic : (y.1.1 + y.2.1).Monic := by
      rw [add_comm]
      exact y.2.2.1.add_of_left hdeg
    have hnat : (y.1.1 + y.2.1).natDegree = n := by
      rw [natDegree_add_eq_right_of_natDegree_lt (by rw [y.1.2.2, y.2.2.2]; exact hmn),
        y.2.2.2]
    refine ⟨(⟨y.1.1 + y.2.1, hmonic, hnat⟩, y.1), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hPi, ?_⟩
      show Irreducible ((y.1.1 + y.2.1) - y.1.1)
      rw [add_sub_cancel_left]
      exact hQi
    · refine Prod.ext rfl (Subtype.ext ?_)
      show (y.1.1 + y.2.1) - y.1.1 = y.2.1
      exact add_sub_cancel_left _ _

/-- `irredPairSet` 的基数是个数之积。 -/
theorem card_irredPairSet (m n : ℕ) :
    (irredPairSet m n).card = irredCount m * irredCount n := by
  classical
  unfold irredPairSet irredCount
  rw [show (Finset.univ : Finset ({P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m} ×
      {Q : (ZMod 3)[X] // Q.Monic ∧ Q.natDegree = n})) = Finset.univ ×ˢ Finset.univ from
    Finset.univ_product_univ.symm]
  rw [show ((Finset.univ ×ˢ Finset.univ : Finset ({P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m} ×
      {Q : (ZMod 3)[X] // Q.Monic ∧ Q.natDegree = n})).filter
      (fun y => Irreducible y.1.1 ∧ Irreducible y.2.1)) =
      (Finset.univ.filter (fun P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m} =>
        Irreducible P.1)).product
      (Finset.univ.filter (fun Q : {Q : (ZMod 3)[X] // Q.Monic ∧ Q.natDegree = n} =>
        Irreducible Q.1)) from by
    ext y
    simp [Finset.mem_product]]
  exact Finset.card_product _ _

/-- 目标和等于 `repPairSet` 的基数。 -/
theorem sum_polyRepCount_eq_card (m n : ℕ) :
    (∑ F : {F : (ZMod 3)[X] // F.Monic ∧ F.natDegree = n}, polyRepCount F.1 m)
      = (repPairSet m n).card := by
  classical
  unfold repPairSet
  rw [show (Finset.univ : Finset ({F : (ZMod 3)[X] // F.Monic ∧ F.natDegree = n} ×
      {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m})) = Finset.univ ×ˢ Finset.univ from
    Finset.univ_product_univ.symm]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun F _ => ?_)
  rw [polyRepCount, Finset.card_filter]

/-- 总供给恒等式：`Σ_F R_m(F) = I(m)·I(n)`。 -/
theorem sum_polyRepCount {m n : ℕ} (hmn : m < n) :
    (∑ F : {F : (ZMod 3)[X] // F.Monic ∧ F.natDegree = n}, polyRepCount F.1 m)
      = irredCount m * irredCount n := by
  rw [sum_polyRepCount_eq_card, card_repPairs_eq hmn, card_irredPairSet]

end Supply

section Shifted

open scoped BigOperators

/-- 差 `h` 上 `d` 次首一不可约对（`P` 与 `P + h`）的个数。 -/
noncomputable def shiftCount (d : ℕ) (h : (ZMod 3)[X]) : ℕ := by
  classical
  exact (Finset.univ.filter (fun P : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = d} =>
    Irreducible P.1 ∧ Irreducible (P.1 + h))).card

/-- `shiftCount` 不超过不可约个数。 -/
theorem shiftCount_le_irredCount (d : ℕ) (h : (ZMod 3)[X]) :
    shiftCount d h ≤ irredCount d := by
  classical
  unfold shiftCount irredCount
  apply Finset.card_le_card
  intro P hP
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
  exact hP.1

/-- 次数 `< m` 的多项式构成有限类型。 -/
noncomputable instance shiftIndexFintype (m : ℕ) :
    Fintype (Polynomial.degreeLT (ZMod 3) m) :=
  Fintype.ofEquiv (Fin m → ZMod 3) (Polynomial.degreeLTEquiv (ZMod 3) m).symm

end Shifted

section SecondMoment

open scoped BigOperators

/-- 目标与其两个表示构成的三元组：`(F, P₁, P₂)`，两端都不可约。 -/
noncomputable def repTripleSet (m n : ℕ) :
    Finset ({F : (ZMod 3)[X] // F.Monic ∧ F.natDegree = n} ×
      {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m} ×
      {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m}) := by
  classical
  exact Finset.univ.filter (fun x =>
    Irreducible x.2.1.1 ∧ Irreducible (x.1.1 - x.2.1.1) ∧
      Irreducible x.2.2.1 ∧ Irreducible (x.1.1 - x.2.2.1))

/-- 差 `h`（次数 `< m`）与差对 `(P, Q)`：`P` 与 `P + h`、`Q` 与 `Q + h` 均不可约。 -/
noncomputable def shiftedPairSet (m n : ℕ) :
    Finset (Polynomial.degreeLT (ZMod 3) m ×
      {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m} ×
      {Q : (ZMod 3)[X] // Q.Monic ∧ Q.natDegree = n}) := by
  classical
  exact Finset.univ.filter (fun x =>
    Irreducible x.2.1.1 ∧ Irreducible (x.2.1.1 + (x.1.1 : (ZMod 3)[X])) ∧
      Irreducible x.2.2.1 ∧ Irreducible (x.2.2.1 + (x.1.1 : (ZMod 3)[X])))

end SecondMoment

section SecondMomentAux

/-- 两个同次首一多项式之差次数严格更小。 -/
theorem degree_sub_lt_of_monic {P Q : (ZMod 3)[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hdeg : Q.natDegree = P.natDegree) : (P - Q).degree < (P.natDegree : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  rcases lt_or_eq_of_le hk with hlt | rfl
  · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
  · rw [coeff_sub, hP.coeff_natDegree, ← hdeg, hQ.coeff_natDegree, sub_self]

/-- 加一个次数更小的多项式保持首一与次数。 -/
theorem monic_add_of_natDegree_lt {P h : (ZMod 3)[X]} (hP : P.Monic)
    (hh : h.natDegree < P.natDegree) :
    (P + h).Monic ∧ (P + h).natDegree = P.natDegree := by
  rcases eq_or_ne h 0 with rfl | hh0
  · exact ⟨by simpa using hP, by simp⟩
  · have hd : h.degree < P.degree := by
      rw [degree_eq_natDegree hh0, degree_eq_natDegree hP.ne_zero]
      exact_mod_cast hh
    exact ⟨hP.add_of_left hd, natDegree_add_eq_left_of_natDegree_lt hh⟩

end SecondMomentAux

section SecondMomentBij

/-- `degreeLT` 成员的多项式次数严格小于指标（指标为正时）。 -/
theorem natDegree_lt_of_mem_degreeLT {h : (ZMod 3)[X]} {m : ℕ}
    (hh : h ∈ Polynomial.degreeLT (ZMod 3) m) (hm : 1 ≤ m) : h.natDegree < m := by
  rcases eq_or_ne h 0 with rfl | h0
  · rw [natDegree_zero]
    omega
  · have h1 := mem_degreeLT.mp hh
    rw [degree_eq_natDegree h0] at h1
    exact_mod_cast h1

/-- 三元组与差对一一对应：`(F, P₁, P₂) ↦ (P₂ − P₁, P₁, F − P₂)`。 -/
theorem card_repTriple_eq {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    (repTripleSet m n).card = (shiftedPairSet m n).card := by
  classical
  unfold repTripleSet shiftedPairSet
  refine Finset.card_bij
    (fun (x : {F : (ZMod 3)[X] // F.Monic ∧ F.natDegree = n} ×
        {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m} ×
        {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m}) _ =>
      (⟨x.2.2.1 - x.2.1.1, mem_degreeLT.mpr (by
        have h := degree_sub_lt_of_monic x.2.2.2.1 x.2.1.2.1
          (by rw [x.2.1.2.2, x.2.2.2.2])
        rwa [x.2.2.2.2] at h)⟩,
       x.2.1,
       (⟨x.1.1 - x.2.2.1, x.1.2.1.sub_of_left (by
          rw [degree_eq_natDegree x.1.2.1.ne_zero, degree_eq_natDegree x.2.2.2.1.ne_zero,
            x.1.2.2, x.2.2.2.2]
          exact_mod_cast hmn),
        natDegree_sub_complement x.1.2.2 x.2.2.2.2 hmn⟩ :
        {Q : (ZMod 3)[X] // Q.Monic ∧ Q.natDegree = n}))) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨hx.1, ?_, hx.2.2.2, ?_⟩
    · show Irreducible (x.2.1.1 + (x.2.2.1 - x.2.1.1))
      rw [add_sub_cancel]
      exact hx.2.2.1
    · show Irreducible (x.1.1 - x.2.2.1 + (x.2.2.1 - x.2.1.1))
      have h : x.1.1 - x.2.2.1 + (x.2.2.1 - x.2.1.1) = x.1.1 - x.2.1.1 := by ring
      rw [h]
      exact hx.2.1
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hh, hP, hQ⟩ := hxy
    have h1 : x.2.1 = y.2.1 := hP
    have hQ' : x.1.1 - x.2.2.1 = y.1.1 - y.2.2.1 := Subtype.ext_iff.mp hQ
    have hh' : x.2.2.1 - x.2.1.1 = y.2.2.1 - y.2.1.1 := Subtype.ext_iff.mp hh
    have h11 : x.2.1.1 = y.2.1.1 := Subtype.ext_iff.mp h1
    have hP2 : x.2.2.1 = y.2.2.1 := by
      have h := hh'
      rw [h11] at h
      have h2 : x.2.2.1 - y.2.1.1 + y.2.1.1 = y.2.2.1 - y.2.1.1 + y.2.1.1 := by rw [h]
      rwa [sub_add_cancel, sub_add_cancel] at h2
    have hF : x.1.1 = y.1.1 := by
      have h2 : x.1.1 - x.2.2.1 + x.2.2.1 = y.1.1 - y.2.2.1 + y.2.2.1 := by
        rw [hQ', hP2]
      rwa [sub_add_cancel, sub_add_cancel] at h2
    exact Prod.ext (Subtype.ext hF) (Prod.ext h1 (Subtype.ext hP2))
  · intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨-, hPi, hPhi, hQi, hQhi⟩ := hy
    have hhm : (y.1.1 : (ZMod 3)[X]).natDegree < m := natDegree_lt_of_mem_degreeLT y.1.2 hm1
    have hPh : (y.2.1.1 + (y.1.1 : (ZMod 3)[X])).Monic ∧
        (y.2.1.1 + (y.1.1 : (ZMod 3)[X])).natDegree = m := by
      have h := monic_add_of_natDegree_lt y.2.1.2.1
        (show (y.1.1 : (ZMod 3)[X]).natDegree < y.2.1.1.natDegree from by
          rw [y.2.1.2.2]
          exact hhm)
      exact ⟨h.1, h.2.trans y.2.1.2.2⟩
    have hQh : (y.2.2.1 + (y.1.1 : (ZMod 3)[X])).Monic ∧
        (y.2.2.1 + (y.1.1 : (ZMod 3)[X])).natDegree = n := by
      have h := monic_add_of_natDegree_lt y.2.2.2.1
        (show (y.1.1 : (ZMod 3)[X]).natDegree < y.2.2.1.natDegree from by
          rw [y.2.2.2.2]
          exact lt_trans hhm hmn)
      exact ⟨h.1, h.2.trans y.2.2.2.2⟩
    have hF : (y.2.1.1 + (y.2.2.1 + (y.1.1 : (ZMod 3)[X]))).Monic ∧
        (y.2.1.1 + (y.2.2.1 + (y.1.1 : (ZMod 3)[X]))).natDegree = n := by
      have hdegP : y.2.1.1.degree < (y.2.2.1 + (y.1.1 : (ZMod 3)[X])).degree := by
        rw [degree_eq_natDegree y.2.1.2.1.ne_zero, degree_eq_natDegree hQh.1.ne_zero,
          y.2.1.2.2, hQh.2]
        exact_mod_cast hmn
      refine ⟨?_, ?_⟩
      · rw [add_comm]
        exact hQh.1.add_of_left hdegP
      · rw [natDegree_add_eq_right_of_natDegree_lt
          (by rw [y.2.1.2.2, hQh.2]; exact hmn), hQh.2]
    refine ⟨(⟨y.2.1.1 + (y.2.2.1 + (y.1.1 : (ZMod 3)[X])), hF.1, hF.2⟩, y.2.1,
      ⟨y.2.1.1 + (y.1.1 : (ZMod 3)[X]), hPh.1, hPh.2⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hPi, ?_, hPhi, ?_⟩
      · show Irreducible ((y.2.1.1 + (y.2.2.1 + (y.1.1 : (ZMod 3)[X]))) - y.2.1.1)
        rw [add_sub_cancel_left]
        exact hQhi
      · show Irreducible ((y.2.1.1 + (y.2.2.1 + (y.1.1 : (ZMod 3)[X]))) -
            (y.2.1.1 + (y.1.1 : (ZMod 3)[X])))
        have h : (y.2.1.1 + (y.2.2.1 + (y.1.1 : (ZMod 3)[X]))) -
            (y.2.1.1 + (y.1.1 : (ZMod 3)[X])) = (y.2.2.1 : (ZMod 3)[X]) := by ring
        rw [h]
        exact hQi
    · refine Prod.ext (Subtype.ext ?_) (Prod.ext rfl (Subtype.ext ?_))
      · show (y.2.1.1 + (y.1.1 : (ZMod 3)[X])) - y.2.1.1 = (y.1.1 : (ZMod 3)[X])
        ring
      · show (y.2.1.1 + (y.2.2.1 + (y.1.1 : (ZMod 3)[X]))) -
            (y.2.1.1 + (y.1.1 : (ZMod 3)[X])) = (y.2.2.1 : (ZMod 3)[X])
        ring

end SecondMomentBij

section SecondMomentSum

open scoped BigOperators

/-- 差对集合的基数等于 `Σ_h C_m(h)·C_n(h)`。 -/
theorem card_shiftPair_eq_sum (m n : ℕ) :
    (shiftedPairSet m n).card =
      ∑ h : Polynomial.degreeLT (ZMod 3) m,
        shiftCount m (h : (ZMod 3)[X]) * shiftCount n (h : (ZMod 3)[X]) := by
  classical
  unfold shiftedPairSet
  rw [show (Finset.univ : Finset (Polynomial.degreeLT (ZMod 3) m ×
      {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m} ×
      {Q : (ZMod 3)[X] // Q.Monic ∧ Q.natDegree = n})) =
      Finset.univ ×ˢ Finset.univ from Finset.univ_product_univ.symm]
  rw [show (Finset.univ : Finset ({P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m} ×
      {Q : (ZMod 3)[X] // Q.Monic ∧ Q.natDegree = n})) =
      Finset.univ ×ˢ Finset.univ from Finset.univ_product_univ.symm]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Finset.sum_product]
  rw [shiftCount, shiftCount, Finset.card_filter, Finset.card_filter, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  by_cases h1 : Irreducible P.1 ∧ Irreducible (P.1 + (h : (ZMod 3)[X]))
  · by_cases h2 : Irreducible Q.1 ∧ Irreducible (Q.1 + (h : (ZMod 3)[X]))
    · simp [h1, h2]
    · simp [h1, h2]
  · by_cases h2 : Irreducible Q.1 ∧ Irreducible (Q.1 + (h : (ZMod 3)[X]))
    · simp [h1, h2]
    · simp [h1, h2]

end SecondMomentSum

section SecondMomentFinal

open scoped BigOperators

/-- 三元组基数等于 `Σ_F R_m(F)²`。 -/
theorem card_repTriple_eq_sum (m n : ℕ) :
    (repTripleSet m n).card =
      ∑ F : {F : (ZMod 3)[X] // F.Monic ∧ F.natDegree = n}, polyRepCount F.1 m ^ 2 := by
  classical
  unfold repTripleSet
  rw [show (Finset.univ : Finset ({F : (ZMod 3)[X] // F.Monic ∧ F.natDegree = n} ×
      {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m} ×
      {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m})) =
      Finset.univ ×ˢ Finset.univ from Finset.univ_product_univ.symm]
  rw [show (Finset.univ : Finset ({P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m} ×
      {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = m})) =
      Finset.univ ×ˢ Finset.univ from Finset.univ_product_univ.symm]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun F _ => ?_)
  rw [Finset.sum_product]
  simp only [pow_two, polyRepCount, Finset.card_filter]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun P1 _ => ?_)
  refine Finset.sum_congr rfl (fun P2 _ => ?_)
  by_cases h1 : Irreducible P1.1 ∧ Irreducible (F.1 - P1.1)
  · by_cases h2 : Irreducible P2.1 ∧ Irreducible (F.1 - P2.1)
    · simp [h1, h2]
    · simp [h1, h2]
  · by_cases h2 : Irreducible P2.1 ∧ Irreducible (F.1 - P2.1)
    · simp [h1, h2]
    · simp [h1, h2]

/-- 二阶矩恒等式：`Σ_F R_m(F)² = Σ_h C_m(h)·C_n(h)`。 -/
theorem sum_sq_polyRepCount {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    (∑ F : {F : (ZMod 3)[X] // F.Monic ∧ F.natDegree = n}, polyRepCount F.1 m ^ 2) =
      ∑ h : Polynomial.degreeLT (ZMod 3) m,
        shiftCount m (h : (ZMod 3)[X]) * shiftCount n (h : (ZMod 3)[X]) := by
  rw [← card_repTriple_eq_sum, card_repTriple_eq hm1 hmn, card_shiftPair_eq_sum]

end SecondMomentFinal

-- 公理审计
#print axioms card_monicDegree
#print axioms irredCount_mul_le
#print axioms properPowerCount_le
#print axioms ppWeight_le_half
#print axioms natDegree_sub_complement
#print axioms ppWeight_sub_of_irreducible
#print axioms polyRepCount_mul_le_weighted
#print axioms card_bad_le
#print axioms card_badQ_le
#print axioms polyError_le
#print axioms exists_monic_pow
#print axioms exists_witness
#print axioms properPowers_card_le
#print axioms polyError_le_cubic
#print axioms polyRepCount_pos_of_weighted
#print axioms card_repPairs_eq
#print axioms sum_polyRepCount
#print axioms shiftCount_le_irredCount
#print axioms degree_sub_lt_of_monic
#print axioms monic_add_of_natDegree_lt
#print axioms natDegree_lt_of_mem_degreeLT
#print axioms card_repTriple_eq
#print axioms card_repTriple_eq_sum
#print axioms sum_sq_polyRepCount

end FormalDerivativeParity
