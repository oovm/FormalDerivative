import FormalDerivativeParity.Problems.MonicDegreeFintype
import FormalDerivativeParity.Problems.PolynomialGoldbachLocal

/-!
# 一般有限域上的窗口归约链

18 号蓝图 §12.1 的形式化：把 $q=3$ 的 `MonicDegreeFintype` 计数链搬到任意有限域
$K=\mathbb F_q$（`q := Fintype.card K`）。定义与定理逐条镜像，`3` 换成 `q`：

* `irredCountG_mul_le`：$e\,I_q(e)\le q^e$（$e$ 次不可约乘积整除 $X^{q^e}-X$）；
* `properPowersG_card_le`：$d$ 次首一真素数幂个数 $\le d\,q^{\lfloor d/2\rfloor}$；
* `winRepCountG`/`winWeightG`：$(m,n)$ 窗口的 $R_m(F)$ 与 $W_m(F)$；
* `winCountG_mul_le_weight`：$mn\,R_m(F)\le W_m(F)$；
* `winErrorG_le_cubic`：$E(F)=W_{n-1}(F)-(n-1)nR_{n-1}(F)\le 2n^3q^{\lfloor n/2\rfloor}$；
* `fixedFieldGoldbachG_of_weighted_bound`：$q>2$ 且逐目标下界
  $W_{n-1}(F)>2n^3q^{\lfloor n/2\rfloor}$（$\forall F,\ n\ge N$）时
  `FixedFieldGoldbach` 成立。

这就是 §12 定理 12.1 的初等归约层：解析输入（窗口卷积渐近 $(\ast)$，§12.2）
一旦补上，固定大域强哥德巴赫即闭合。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators Classical

variable {K : Type*} [Field K] [Fintype K]

/-- 底域大小 $q$。 -/
noncomputable abbrev fieldCard (K : Type*) [Fintype K] : ℕ := Fintype.card K

section IrredCount

/-- `K` 上 `e` 次首一不可约多项式的个数 `I_q(e)`。 -/
noncomputable def irredCountG (K : Type*) [Field K] [Fintype K] (e : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : {p : K[X] // p.Monic ∧ p.natDegree = e} =>
    Irreducible p.1)).card

/-- 计数引理：`e * I_q(e) ≤ q ^ e`。 -/
theorem irredCountG_mul_le (e : ℕ) : e * irredCountG K e ≤ fieldCard K ^ e := by
  rcases e with _ | e
  · simp [irredCountG]
  set q := fieldCard K with hq
  set N : K[X] := X ^ (q ^ (e + 1)) - X with hN
  set S : Finset {p : K[X] // p.Monic ∧ p.natDegree = e + 1} :=
    Finset.univ.filter (fun p => Irreducible p.1) with hS
  have hq1 : 1 < q := Fintype.one_lt_card
  have hdvd : ∀ p ∈ S, p.1 ∣ N := by
    intro p hp
    have hirr : Irreducible p.1 := (Finset.mem_filter.mp hp).2
    have hdeg : p.1.natDegree = e + 1 := p.2.2
    have hd : p.1.natDegree ∣ (e + 1) := by rw [hdeg]
    have h := (Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (f := p.1) hirr
      (n := e + 1)).mp hd
    simpa [hN, hq, Nat.card_eq_fintype_card] using h
  have hpair : ∀ p ∈ S, ∀ r ∈ S, p ≠ r → IsCoprime p.1 r.1 := by
    intro p hp r hr hpr
    have hp' : Irreducible p.1 := (Finset.mem_filter.mp hp).2
    have hr' : Irreducible r.1 := (Finset.mem_filter.mp hr).2
    rw [hp'.coprime_iff_not_dvd]
    intro hd
    exact hpr (Subtype.ext
      (eq_of_monic_of_associated p.2.1 r.2.1 (hp'.associated_of_dvd hr' hd)))
  have hprod : (∏ p ∈ S, p.1) ∣ N := by
    have key : ∀ T : Finset {p : K[X] // p.Monic ∧ p.natDegree = e + 1},
        (∀ p ∈ T, p.1 ∣ N) →
        (∀ p ∈ T, ∀ r ∈ T, p ≠ r → IsCoprime p.1 r.1) →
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
              (fun p hp r hr hpr =>
                hTpair p (Finset.mem_insert_of_mem hp) r (Finset.mem_insert_of_mem hr) hpr)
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
  have hdegN : natDegree N = q ^ (e + 1) := by
    rw [hN]
    exact natDegree_X_pow_sub_X (Nat.one_lt_pow (n := e + 1) (by omega) (by omega))
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0] at hdegN
    rw [natDegree_zero] at hdegN
    exact pow_ne_zero _ (by omega) hdegN.symm
  have hle : natDegree (∏ p ∈ S, p.1) ≤ natDegree N :=
    natDegree_le_of_dvd hprod hN0
  rw [hdegprod, hdegN] at hle
  simpa [irredCountG, hS] using hle

end IrredCount

section Weight

/-- 素数幂权重 `Λ` 的具体化：不可约取次数；真幂 `L ^ j`（`j ≥ 2`）取底的次数；其余零。 -/
noncomputable def ppWeightG (f : K[X]) : ℕ :=
  if Irreducible f then f.natDegree
    else if h : ∃ (L : K[X]) (j : ℕ), Irreducible L ∧ 2 ≤ j ∧ f = L ^ j then
      (Classical.choose h).natDegree
    else 0

theorem ppWeightG_irreducible {f : K[X]} (h : Irreducible f) :
    ppWeightG f = f.natDegree := by
  unfold ppWeightG
  rw [if_pos h]

theorem ppWeightG_eq_zero {f : K[X]} (h1 : ¬ Irreducible f)
    (h2 : ¬ ∃ (L : K[X]) (j : ℕ), Irreducible L ∧ 2 ≤ j ∧ f = L ^ j) :
    ppWeightG f = 0 := by
  unfold ppWeightG
  rw [if_neg h1, dif_neg h2]

theorem ppWeightG_le_half {f : K[X]} (h1 : ¬ Irreducible f) :
    ppWeightG f ≤ f.natDegree / 2 := by
  unfold ppWeightG
  by_cases h2 : ∃ (L : K[X]) (j : ℕ), Irreducible L ∧ 2 ≤ j ∧ f = L ^ j
  · rw [if_neg h1, dif_pos h2]
    set L := Classical.choose h2 with hL
    obtain ⟨j, _hirr, hj2, hf⟩ := Classical.choose_spec h2
    have hf' : f = L ^ j := by rw [hf, ← hL]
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

theorem ppWeightG_le_natDegree (f : K[X]) : ppWeightG f ≤ f.natDegree := by
  unfold ppWeightG
  by_cases h1 : Irreducible f
  · rw [if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : ∃ (L : K[X]) (j : ℕ), Irreducible L ∧ 2 ≤ j ∧ f = L ^ j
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

end Weight

section MonicNormalization

/-- 首一真幂可取首一底。 -/
theorem exists_monic_powG {f : K[X]} (hf : f.Monic) {L : K[X]} {j : ℕ}
    (hirr : Irreducible L) (hfL : f = L ^ j) :
    ∃ L' : K[X], L'.Monic ∧ Irreducible L' ∧ f = L' ^ j := by
  have hL0 : L ≠ 0 := hirr.ne_zero
  set c : K := L.leadingCoeff with hc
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

theorem natDegree_sub_eq_left_of_natDegree_ltG {F P : K[X]}
    (h : P.natDegree < F.natDegree) :
    (F - P).natDegree = F.natDegree := by
  rw [sub_eq_add_neg]
  exact natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_neg])

theorem natDegree_sub_complementG {F P : K[X]} {m n : ℕ}
    (hFn : F.natDegree = n) (hP : P.natDegree = m) (hmn : m < n) :
    (F - P).natDegree = n := by
  rw [natDegree_sub_eq_left_of_natDegree_ltG (by omega), hFn]

theorem ppWeightG_sub_of_irreducible {F P : K[X]} {m n : ℕ}
    (hFn : F.natDegree = n) (hP : P.natDegree = m) (hmn : m < n)
    (hirr : Irreducible (F - P)) :
    ppWeightG (F - P) = n := by
  rw [ppWeightG_irreducible hirr, natDegree_sub_complementG hFn hP hmn]

end ComplementDegree

section Counts

/-- `m` 次首一加数中两端都不可约的个数 `R_m(F)`。 -/
noncomputable def winRepCountG (F : K[X]) (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun P : {P : K[X] // P.Monic ∧ P.natDegree = m} =>
    Irreducible P.1 ∧ Irreducible (F - P.1))).card

/-- 素数幂加权和 `W_m(F)`。 -/
noncomputable def winWeightG (F : K[X]) (m : ℕ) : ℕ :=
  ∑ P : {P : K[X] // P.Monic ∧ P.natDegree = m},
    ppWeightG P.1 * ppWeightG (F - P.1)

/-- 主不等式：`mn · R_m(F) ≤ W_m(F)`。 -/
theorem winCountG_mul_le_weight {F : K[X]} {m n : ℕ}
    (hFn : F.natDegree = n) (hmn : m < n) :
    m * n * winRepCountG F m ≤ winWeightG F m := by
  have hpoint : ∀ P : {P : K[X] // P.Monic ∧ P.natDegree = m},
      (if Irreducible P.1 ∧ Irreducible (F - P.1) then m * n else 0) ≤
        ppWeightG P.1 * ppWeightG (F - P.1) := by
    intro P
    by_cases h : Irreducible P.1 ∧ Irreducible (F - P.1)
    · rw [if_pos h]
      rw [ppWeightG_irreducible h.1, P.2.2,
        ppWeightG_sub_of_irreducible hFn P.2.2 hmn h.2]
    · rw [if_neg h]
      exact Nat.zero_le _
  have hsum : (∑ P : {P : K[X] // P.Monic ∧ P.natDegree = m},
      (if Irreducible P.1 ∧ Irreducible (F - P.1) then m * n else 0)) ≤
        winWeightG F m :=
    Finset.sum_le_sum (fun P _ => hpoint P)
  have hleft : (∑ P : {P : K[X] // P.Monic ∧ P.natDegree = m},
      (if Irreducible P.1 ∧ Irreducible (F - P.1) then m * n else 0))
        = m * n * winRepCountG F m := by
    rw [winRepCountG, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm (m * n)]
  rw [← hleft]
  exact hsum

end Counts

section ProperPowerCard

/-- 次数 `d` 的首一真素数幂（`L ^ j`，`j ≥ 2`）集合。 -/
noncomputable def properPowersG (d : ℕ) :
    Finset {f : K[X] // f.Monic ∧ f.natDegree = d} :=
  Finset.univ.filter (fun f =>
    ∃ (L : K[X]) (j : ℕ), Irreducible L ∧ 2 ≤ j ∧ (f : K[X]) = L ^ j)

/-- 真幂见证：指数 `j ∈ [2, d]` 与首一不可约底 `L`（`deg L = d / j`）。 -/
abbrev PpWitnessG (d : ℕ) :=
  Σ j : {j : ℕ // j ∈ Finset.Icc 2 d},
    {L : K[X] // L.Monic ∧ L.natDegree = d / (j : ℕ) ∧ Irreducible L}

/-- 每个首一真幂都有首一见证。 -/
theorem exists_witnessG {d : ℕ} {f : {f : K[X] // f.Monic ∧ f.natDegree = d}}
    (hf : f ∈ properPowersG d) :
    ∃ w : PpWitnessG d, (w.2.1 : K[X]) ^ ((w.1 : ℕ)) = (f : K[X]) := by
  rw [properPowersG, Finset.mem_filter] at hf
  obtain ⟨-, L, j, hirr, hj2, hfL⟩ := hf
  obtain ⟨L', hL'm, hL'i, hf'⟩ := exists_monic_powG f.2.1 hirr hfL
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

/-- 真幂个数不超过 `d · q ^ (d / 2)`。 -/
theorem properPowersG_card_le (d : ℕ) :
    (properPowersG (K := K) d).card ≤ d * fieldCard K ^ (d / 2) := by
  set q := fieldCard K with hq
  have hq1 : 1 ≤ q := by
    have : 1 < q := Fintype.one_lt_card
    omega
  let e : {f : {f : K[X] // f.Monic ∧ f.natDegree = d} //
      f ∈ properPowersG d} → (Σ _j : ℕ, K[X]) :=
    fun f => Sigma.mk ((Classical.choose (exists_witnessG f.2)).1 : ℕ)
      ((Classical.choose (exists_witnessG f.2)).2.1)
  have hspec : ∀ f : {f : {f : K[X] // f.Monic ∧ f.natDegree = d} //
      f ∈ properPowersG d},
      (Classical.choose (exists_witnessG f.2)).2.1 ^
          ((Classical.choose (exists_witnessG f.2)).1 : ℕ) = (f.1 : K[X]) :=
    fun f => Classical.choose_spec (exists_witnessG f.2)
  have hinj : Function.Injective e := by
    intro f g hfg
    have h1 : ((Classical.choose (exists_witnessG f.2)).1 : ℕ) =
        ((Classical.choose (exists_witnessG g.2)).1 : ℕ) := congrArg Sigma.fst hfg
    have h2 : (Classical.choose (exists_witnessG f.2)).2.1 =
        (Classical.choose (exists_witnessG g.2)).2.1 := congrArg Sigma.snd hfg
    have h : (f.1 : K[X]) = (g.1 : K[X]) := by
      calc (f.1 : K[X]) = (Classical.choose (exists_witnessG f.2)).2.1 ^
            ((Classical.choose (exists_witnessG f.2)).1 : ℕ) := (hspec f).symm
        _ = (Classical.choose (exists_witnessG g.2)).2.1 ^
            ((Classical.choose (exists_witnessG f.2)).1 : ℕ) := by rw [h2]
        _ = (Classical.choose (exists_witnessG g.2)).2.1 ^
            ((Classical.choose (exists_witnessG g.2)).1 : ℕ) := by rw [h1]
        _ = (g.1 : K[X]) := hspec g
    exact Subtype.ext (Subtype.ext h)
  set S : Finset (Σ _j : ℕ, K[X]) :=
    (Finset.Icc 2 d).sigma (fun j =>
      (Finset.univ : Finset {L : K[X] // L.Monic ∧ L.natDegree = d / j}).image
        (fun L => L.1)) with hS
  have hmem : ∀ f ∈ (properPowersG d).attach, e f ∈ S := by
    intro f _
    obtain ⟨hLm, hLd, -⟩ := (Classical.choose (exists_witnessG f.2)).2.2
    have hjI : ((Classical.choose (exists_witnessG f.2)).1 : ℕ) ∈ Finset.Icc 2 d :=
      (Classical.choose (exists_witnessG f.2)).1.2
    refine Finset.mem_sigma.mpr ⟨hjI, ?_⟩
    refine Finset.mem_image.mpr
      ⟨⟨(Classical.choose (exists_witnessG f.2)).2.1, hLm, hLd⟩, Finset.mem_univ _, rfl⟩
  have h1 : (properPowersG (K := K) d).card =
      ((properPowersG d).attach.image e).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have h2 : ((properPowersG d).attach.image e).card ≤ S.card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
    exact hmem f hf
  have h3 : S.card ≤ d * q ^ (d / 2) := by
    rw [hS, Finset.card_sigma]
    calc ∑ j ∈ Finset.Icc 2 d,
          ((Finset.univ : Finset {L : K[X] // L.Monic ∧ L.natDegree = d / j}).image
            (fun L => L.1)).card
        ≤ ∑ j ∈ Finset.Icc 2 d, q ^ (d / j) := by
          apply Finset.sum_le_sum
          intro j _
          calc ((Finset.univ : Finset {L : K[X] // L.Monic ∧ L.natDegree = d / j}).image
                (fun L => L.1)).card
              ≤ (Finset.univ : Finset {L : K[X] // L.Monic ∧ L.natDegree = d / j}).card :=
                Finset.card_image_le
            _ = q ^ (d / j) := by
                rw [Finset.card_univ, card_monicDegree, hq]
      _ ≤ ∑ _j ∈ Finset.Icc 2 d, q ^ (d / 2) := by
          apply Finset.sum_le_sum
          intro j hj
          exact Nat.pow_le_pow_right hq1
            (Nat.div_le_div_left (Finset.mem_Icc.mp hj).1 (by omega))
      _ = (Finset.Icc 2 d).card * q ^ (d / 2) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ d * q ^ (d / 2) := by
          apply Nat.mul_le_mul_right
          rw [Nat.card_Icc]
          omega
  omega

end ProperPowerCard

section ErrorAssembly

/-- 权重非零且不可约的 `d` 次多项式集合。 -/
noncomputable def badSetG (d : ℕ) :
    Finset {P : K[X] // P.Monic ∧ P.natDegree = d} :=
  Finset.univ.filter (fun P => ppWeightG P.1 ≠ 0 ∧ ¬ Irreducible P.1)

theorem card_badG_le (d : ℕ) :
    (badSetG (K := K) d).card ≤ (properPowersG (K := K) d).card := by
  apply Finset.card_le_card
  intro P hP
  rw [badSetG, Finset.mem_filter] at hP
  obtain ⟨-, hw0, hni⟩ := hP
  rw [properPowersG, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  by_contra hwit
  exact hw0 (ppWeightG_eq_zero hni hwit)

/-- 互补端为真幂的 `m` 次加数集合。 -/
noncomputable def badQSetG (F : K[X]) (m : ℕ) :
    Finset {P : K[X] // P.Monic ∧ P.natDegree = m} :=
  Finset.univ.filter (fun P => ppWeightG (F - P.1) ≠ 0 ∧ ¬ Irreducible (F - P.1))

theorem card_badQG_le {F : K[X]} {m n : ℕ}
    (hF : F.Monic) (hFn : F.natDegree = n) (hmn : m < n) :
    (badQSetG F m).card ≤ (properPowersG (K := K) n).card := by
  set e : {P : K[X] // P.Monic ∧ P.natDegree = m} →
      {Q : K[X] // Q.Monic ∧ Q.natDegree = n} :=
    fun P => ⟨F - P.1, hF.sub_of_left (by
      rw [degree_eq_natDegree hF.ne_zero, degree_eq_natDegree P.2.1.ne_zero, hFn, P.2.2]
      exact_mod_cast hmn), by
      rw [natDegree_sub_complementG hFn P.2.2 hmn]⟩ with he
  have hinj : Function.Injective e := by
    intro P Q hPQ
    have h : F - P.1 = F - Q.1 := congrArg Subtype.val hPQ
    exact Subtype.ext (sub_right_injective h)
  have hmem : ∀ P ∈ badQSetG F m, e P ∈ properPowersG n := by
    intro P hP
    rw [badQSetG, Finset.mem_filter] at hP
    obtain ⟨-, hw0, hni⟩ := hP
    rw [properPowersG, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hwit
    exact hw0 (ppWeightG_eq_zero hni hwit)
  calc (badQSetG F m).card = ((badQSetG F m).image e).card := by
        rw [Finset.card_image_of_injective]
        exact hinj
    _ ≤ (properPowersG n).card := by
        apply Finset.card_le_card
        intro Q hQ
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
        exact hmem P hP

/-- 误差上界：`E(F) = W - mn·R` 不超过两端真幂各自的贡献。 -/
theorem winErrorG_le {F : K[X]} {m n : ℕ}
    (hF : F.Monic) (hFn : F.natDegree = n) (hmn : m < n) :
    winWeightG F m - m * n * winRepCountG F m ≤
      (m / 2) * n * (badSetG (K := K) m).card + m * (n / 2) * (badQSetG F m).card := by
  have hQdeg : ∀ P : {P : K[X] // P.Monic ∧ P.natDegree = m},
      (F - P.1).natDegree = n := fun P => natDegree_sub_complementG hFn P.2.2 hmn
  have hpoint : ∀ P : {P : K[X] // P.Monic ∧ P.natDegree = m},
      ppWeightG P.1 * ppWeightG (F - P.1) ≤
        (if Irreducible P.1 ∧ Irreducible (F - P.1) then m * n else 0) +
        (if ppWeightG P.1 ≠ 0 ∧ ¬ Irreducible P.1 then (m / 2) * n else 0) +
        (if ppWeightG (F - P.1) ≠ 0 ∧ ¬ Irreducible (F - P.1) then m * (n / 2) else 0) := by
    intro P
    have hwP : ppWeightG P.1 ≤ m := by
      have := ppWeightG_le_natDegree P.1
      rwa [P.2.2] at this
    have hwQ : ppWeightG (F - P.1) ≤ n := by
      have := ppWeightG_le_natDegree (F - P.1)
      rwa [hQdeg P] at this
    rcases eq_or_ne (ppWeightG P.1) 0 with h0 | h0
    · rw [h0, zero_mul]
      exact Nat.zero_le _
    rcases eq_or_ne (ppWeightG (F - P.1)) 0 with h1 | h1
    · rw [h1, mul_zero]
      exact Nat.zero_le _
    by_cases hP : Irreducible P.1
    · by_cases hQ : Irreducible (F - P.1)
      · rw [if_pos ⟨hP, hQ⟩, if_neg (by simp [hP]), if_neg (by simp [hQ])]
        rw [ppWeightG_irreducible hP, P.2.2,
          ppWeightG_sub_of_irreducible hFn P.2.2 hmn hQ]
        omega
      · rw [if_neg (by simp [hQ]), if_neg (by simp [hP]), if_pos ⟨h1, hQ⟩]
        have hq : ppWeightG (F - P.1) ≤ n / 2 := by
          have := ppWeightG_le_half hQ
          rwa [hQdeg P] at this
        calc ppWeightG P.1 * ppWeightG (F - P.1) ≤ m * (n / 2) := Nat.mul_le_mul hwP hq
          _ ≤ 0 + 0 + m * (n / 2) := by omega
    · by_cases hQ : Irreducible (F - P.1)
      · rw [if_neg (by simp [hP]), if_pos ⟨h0, hP⟩, if_neg (by simp [hQ])]
        have hp : ppWeightG P.1 ≤ m / 2 := by
          have := ppWeightG_le_half hP
          rwa [P.2.2] at this
        calc ppWeightG P.1 * ppWeightG (F - P.1) ≤ (m / 2) * n := Nat.mul_le_mul hp hwQ
          _ ≤ 0 + (m / 2) * n + 0 := by omega
      · rw [if_neg (by simp [hP]), if_pos ⟨h0, hP⟩, if_pos ⟨h1, hQ⟩]
        have hp : ppWeightG P.1 ≤ m / 2 := by
          have := ppWeightG_le_half hP
          rwa [P.2.2] at this
        have hq : ppWeightG (F - P.1) ≤ n / 2 := by
          have := ppWeightG_le_half hQ
          rwa [hQdeg P] at this
        calc ppWeightG P.1 * ppWeightG (F - P.1) ≤ (m / 2) * (n / 2) := Nat.mul_le_mul hp hq
          _ ≤ 0 + (m / 2) * n + m * (n / 2) := by
              have : (m / 2) * (n / 2) ≤ (m / 2) * n := Nat.mul_le_mul_left _ (by omega)
              omega
  have hsum1 : (∑ P : {P : K[X] // P.Monic ∧ P.natDegree = m},
      (if Irreducible P.1 ∧ Irreducible (F - P.1) then m * n else 0))
      = m * n * winRepCountG F m := by
    rw [winRepCountG, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm (m * n)]
  have hsum2 : (∑ P : {P : K[X] // P.Monic ∧ P.natDegree = m},
      (if ppWeightG P.1 ≠ 0 ∧ ¬ Irreducible P.1 then (m / 2) * n else 0))
      = (m / 2) * n * (badSetG (K := K) m).card := by
    rw [badSetG, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm ((m / 2) * n)]
  have hsum3 : (∑ P : {P : K[X] // P.Monic ∧ P.natDegree = m},
      (if ppWeightG (F - P.1) ≠ 0 ∧ ¬ Irreducible (F - P.1) then m * (n / 2) else 0))
      = m * (n / 2) * (badQSetG F m).card := by
    rw [badQSetG, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm (m * (n / 2))]
  have hle : winWeightG F m ≤
      m * n * winRepCountG F m + (m / 2) * n * (badSetG (K := K) m).card +
        m * (n / 2) * (badQSetG F m).card := by
    calc winWeightG F m
        = ∑ P : {P : K[X] // P.Monic ∧ P.natDegree = m},
            ppWeightG P.1 * ppWeightG (F - P.1) := rfl
      _ ≤ ∑ P : {P : K[X] // P.Monic ∧ P.natDegree = m},
            ((if Irreducible P.1 ∧ Irreducible (F - P.1) then m * n else 0) +
            (if ppWeightG P.1 ≠ 0 ∧ ¬ Irreducible P.1 then (m / 2) * n else 0) +
            (if ppWeightG (F - P.1) ≠ 0 ∧ ¬ Irreducible (F - P.1) then m * (n / 2) else 0)) :=
        Finset.sum_le_sum (fun P _ => hpoint P)
      _ = (∑ P : {P : K[X] // P.Monic ∧ P.natDegree = m},
            (if Irreducible P.1 ∧ Irreducible (F - P.1) then m * n else 0)) +
          (∑ P : {P : K[X] // P.Monic ∧ P.natDegree = m},
            (if ppWeightG P.1 ≠ 0 ∧ ¬ Irreducible P.1 then (m / 2) * n else 0)) +
          (∑ P : {P : K[X] // P.Monic ∧ P.natDegree = m},
            (if ppWeightG (F - P.1) ≠ 0 ∧ ¬ Irreducible (F - P.1) then m * (n / 2) else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = m * n * winRepCountG F m + (m / 2) * n * (badSetG (K := K) m).card +
            m * (n / 2) * (badQSetG F m).card := by
        rw [hsum1, hsum2, hsum3]
  have hmono : m * n * winRepCountG F m ≤ winWeightG F m :=
    winCountG_mul_le_weight hFn hmn
  omega

/-- 数值误差界：`E(F) ≤ 2·n³·q^(n/2)`（`m = n − 1`）。 -/
theorem winErrorG_le_cubic {F : K[X]} {n : ℕ}
    (hF : F.Monic) (hFn : F.natDegree = n) (h : 2 ≤ n) :
    winWeightG F (n - 1) - (n - 1) * n * winRepCountG F (n - 1) ≤
      2 * (n ^ 3 * fieldCard K ^ (n / 2)) := by
  set q := fieldCard K with hq
  have hq1 : 1 ≤ q := by
    have : 1 < q := Fintype.one_lt_card
    omega
  have hmn : n - 1 < n := by omega
  have hE := winErrorG_le (m := n - 1) (n := n) hF hFn hmn
  have hA : ((n - 1) / 2) * n * (badSetG (K := K) (n - 1)).card ≤
      ((n - 1) / 2) * n * ((n - 1) * q ^ ((n - 1) / 2)) :=
    Nat.mul_le_mul_left _ ((card_badG_le (n - 1)).trans
      (properPowersG_card_le (K := K) (n - 1)))
  have hB : (n - 1) * (n / 2) * (badQSetG F (n - 1)).card ≤
      (n - 1) * (n / 2) * (n * q ^ (n / 2)) :=
    Nat.mul_le_mul_left _ ((card_badQG_le hF hFn hmn).trans
      (properPowersG_card_le n))
  have hp : q ^ ((n - 1) / 2) ≤ q ^ (n / 2) :=
    Nat.pow_le_pow_right hq1 (by omega)
  have h3 : ((n - 1) / 2) * n * ((n - 1) * q ^ ((n - 1) / 2)) ≤ n ^ 3 * q ^ (n / 2) := by
    have h4 : (n - 1) / 2 ≤ n := by omega
    have h5 : n - 1 ≤ n := by omega
    have h6 : ((n - 1) / 2) * n * (n - 1) ≤ n * n * n :=
      Nat.mul_le_mul (Nat.mul_le_mul h4 le_rfl) h5
    calc ((n - 1) / 2) * n * ((n - 1) * q ^ ((n - 1) / 2))
        = (((n - 1) / 2) * n * (n - 1)) * q ^ ((n - 1) / 2) := by ring
      _ ≤ (n * n * n) * q ^ (n / 2) := Nat.mul_le_mul h6 hp
      _ = n ^ 3 * q ^ (n / 2) := by ring
  have h4 : (n - 1) * (n / 2) * (n * q ^ (n / 2)) ≤ n ^ 3 * q ^ (n / 2) := by
    have h5 : n - 1 ≤ n := by omega
    have h6 : n / 2 ≤ n := by omega
    have h7 : (n - 1) * (n / 2) * n ≤ n * n * n :=
      Nat.mul_le_mul (Nat.mul_le_mul h5 h6) le_rfl
    calc (n - 1) * (n / 2) * (n * q ^ (n / 2))
        = ((n - 1) * (n / 2) * n) * q ^ (n / 2) := by ring
      _ ≤ (n * n * n) * q ^ (n / 2) := Nat.mul_le_mul h7 le_rfl
      _ = n ^ 3 * q ^ (n / 2) := by ring
  calc winWeightG F (n - 1) - (n - 1) * n * winRepCountG F (n - 1)
      ≤ ((n - 1) / 2) * n * (badSetG (K := K) (n - 1)).card +
          (n - 1) * (n / 2) * (badQSetG F (n - 1)).card := hE
    _ ≤ n ^ 3 * q ^ (n / 2) + n ^ 3 * q ^ (n / 2) :=
        Nat.add_le_add (hA.trans h3) (hB.trans h4)
    _ = 2 * (n ^ 3 * q ^ (n / 2)) := by ring

end ErrorAssembly

section Reduction

/-- 正性判据：加权和超过误差界即有表示。 -/
theorem winRepCountG_pos_of_weighted {F : K[X]} {n : ℕ}
    (hF : F.Monic) (hFn : F.natDegree = n) (h : 2 ≤ n)
    (hW : 2 * (n ^ 3 * fieldCard K ^ (n / 2)) < winWeightG F (n - 1)) :
    0 < winRepCountG F (n - 1) := by
  by_contra hR
  have hR0 : winRepCountG F (n - 1) = 0 := by omega
  have hmn : n - 1 < n := by omega
  have hmono : (n - 1) * n * winRepCountG F (n - 1) ≤ winWeightG F (n - 1) :=
    winCountG_mul_le_weight hFn hmn
  have herr := winErrorG_le_cubic (F := F) (n := n) hF hFn h
  rw [hR0, Nat.mul_zero, Nat.sub_zero] at herr
  omega

/-- 计数为正即给出 `(m, n)` 表示。 -/
theorem hasGoldbachAtDegree_of_winRepCountG_pos {F : K[X]} (hF : F.Monic)
    {m n : ℕ} (hFn : F.natDegree = n) (hmn : m < n) (h : 0 < winRepCountG F m) :
    HasGoldbachAtDegree F m := by
  unfold winRepCountG at h
  rw [Finset.card_pos] at h
  obtain ⟨P, hP⟩ := h
  rw [Finset.mem_filter] at hP
  obtain ⟨-, hirr, hcom⟩ := hP
  refine ⟨by omega, P.1, P.2.1, P.2.2, hirr, ?_, ?_, hcom⟩
  · exact hF.sub_of_left (by
      rw [degree_eq_natDegree hF.ne_zero, degree_eq_natDegree P.2.1.ne_zero, hFn, P.2.2]
      exact_mod_cast hmn)
  · rw [natDegree_sub_complementG hFn P.2.2 hmn, hFn]

/-- **§12.1 的归约定理（一般有限域）**：逐目标加权下界即得 `FixedFieldGoldbach`
    （命题自带局部可容许假设；$q\ge3$ 时该假设对一切 $F$ 自动成立）。 -/
theorem fixedFieldGoldbachG_of_weighted_bound
    (h : ∃ N : ℕ, ∀ F : K[X], F.Monic → N ≤ F.natDegree →
      2 * (F.natDegree ^ 3 * fieldCard K ^ (F.natDegree / 2)) <
        winWeightG F (F.natDegree - 1)) :
    FixedFieldGoldbach (K := K) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨max N 2, fun F hF hdeg _ => ?_⟩
  have hn : 2 ≤ F.natDegree := le_trans (le_max_right N 2) hdeg
  exact hasGoldbachAtDegree_of_winRepCountG_pos hF rfl (by omega)
    (winRepCountG_pos_of_weighted hF rfl hn
      (hN F hF (le_trans (le_max_left N 2) hdeg)))

end Reduction

-- 公理审计
#print axioms irredCountG_mul_le
#print axioms properPowersG_card_le
#print axioms winCountG_mul_le_weight
#print axioms winErrorG_le
#print axioms winErrorG_le_cubic
#print axioms winRepCountG_pos_of_weighted
#print axioms fixedFieldGoldbachG_of_weighted_bound

end FormalDerivativeParity
