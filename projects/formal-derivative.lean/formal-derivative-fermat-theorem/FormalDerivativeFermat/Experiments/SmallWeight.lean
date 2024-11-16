import FormalDerivativeFermat.Comparison.IntegerBudget
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# 一般互素三元组上的小权重构造

对 `a + b = c`（两两互素）与素数 `p ∣ a`、`q ∣ b`，只开两个左端权重
`u = w p`、`v = w q`。记

* `A = v_p(a)·a/p`，`B = v_q(b)·b/q`；
* `G = gcd_{s ∣ c} v_s(c)·c/s`。

`c` 侧权重可补齐配平当且仅当 `G ∣ A u + B v`。像的大小为
`H = G / gcd(G, A, B)`；在边长 `L = ⌊√H⌋` 的方框中用抽屉原理得到
`|u|, |v| ≤ L` 的非零解。若退化直线 `e q u = f p v` 上的最短非零向量
长度大于 `L`，则该解非退化，成本不超过 `(e + f)L`。

本文件给出权重的实际构造，并在 `2 + (p − 2) = p` 族上消费已有的
条件性 abc 界。
-/

open scoped BigOperators

namespace FormalDerivative

/-- `c` 侧配平系数的 gcd：`gcd_{s ∣ c} v_s(c)·c/s`。 -/
noncomputable def cSideGcd (c : NatPos) : ℤ :=
  c.1.primeFactors.gcd (fun s => ((c.1.factorization s * (c.1 / s) : ℕ) : ℤ))

/-- 取 `natAbs` 后的 `c` 侧 gcd，作为模数使用。 -/
noncomputable def wGcd (c : NatPos) : ℕ := (cSideGcd c).natAbs

/-- 左侧素数 `p` 的配平系数 `e·a/p`。 -/
def leftCoeffA (a : NatPos) (p : ℕ) : ℤ :=
  (a.1.factorization p : ℤ) * ((a.1 / p : ℕ) : ℤ)

/-- 左侧素数 `q` 的配平系数 `f·b/q`。 -/
def leftCoeffB (b : NatPos) (q : ℕ) : ℤ :=
  (b.1.factorization q : ℤ) * ((b.1 / q : ℕ) : ℤ)

/-- 同余 `A u + B v ≡ 0 (mod N)` 的像大小 `N / gcd(N, A, B)`。 -/
def imageSize (N : ℕ) (A B : ℤ) : ℕ := N / N.gcd (A.natAbs.gcd B.natAbs)

/-- 抽屉原理方框的边长 `⌊√H⌋`。 -/
def boxSize (N : ℕ) (A B : ℤ) : ℕ := Nat.sqrt (imageSize N A B)

/-- 退化直线 `e q u = f p v` 上最短非零向量的最大坐标。 -/
def wDegen (a b : NatPos) (p q : ℕ) : ℕ :=
  let e := a.1.factorization p
  let f := b.1.factorization q
  let g := (e * q).gcd (f * p)
  max (f * p / g) (e * q / g)

lemma cSideGcd_nonneg (c : NatPos) : 0 ≤ cSideGcd c :=
  Finset.Int.finsetGcd_nonneg

/-- `c > 1` 时 `cSideGcd c` 非零。 -/
lemma cSideGcd_ne_zero {c : NatPos} (hc : 1 < c.1) : cSideGcd c ≠ 0 := by
  rw [cSideGcd, Finset.gcd_ne_zero_iff]
  obtain ⟨s, hsp, hsd⟩ := Nat.exists_prime_and_dvd (by omega : c.1 ≠ 1)
  refine ⟨s, ?_, ?_⟩
  · exact Nat.mem_primeFactors.mpr ⟨hsp, hsd, c.2⟩
  · have hpos : 0 < c.1.factorization s := hsp.factorization_pos_of_dvd c.2 hsd
    have hdivpos : 0 < c.1 / s :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero c.2) hsd) hsp.pos
    have : 0 < c.1.factorization s * (c.1 / s) := Nat.mul_pos hpos hdivpos
    exact_mod_cast this.ne'

lemma wGcd_pos {c : NatPos} (hc : 1 < c.1) : 0 < wGcd c := by
  rw [wGcd, Int.natAbs_pos]
  exact cSideGcd_ne_zero hc

/-- `c` 侧配平系数的 Bézout 分解。 -/
lemma exists_cSide_coeffs (c : NatPos) :
    ∃ g : ℕ → ℤ, cSideGcd c =
      ∑ s ∈ c.1.primeFactors,
        ((c.1.factorization s * (c.1 / s) : ℕ) : ℤ) * g s :=
  Finset.gcd_eq_sum_mul _ _

/-- 抽屉原理：存在 `|u|, |v| ≤ L` 的非零整数解，使 `N ∣ A u + B v`。 -/
lemma exists_small_congruence {N : ℕ} (hN : 0 < N) (A B : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧
      u.natAbs ≤ boxSize N A B ∧ v.natAbs ≤ boxSize N A B ∧
      (N : ℤ) ∣ A * u + B * v := by
  haveI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  set d := N.gcd (A.natAbs.gcd B.natAbs) with hd
  set H := imageSize N A B with hH
  set L := boxSize N A B with hL
  have hdvd : d ∣ N := Nat.gcd_dvd_left ..
  have hdvd' : d ∣ A.natAbs :=
    dvd_trans (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
  have hdvd'' : d ∣ B.natAbs :=
    dvd_trans (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)
  have hdA : (d : ℤ) ∣ A := by
    have h := (Int.natAbs_dvd_natAbs (a := (d : ℤ)) (b := A)).mp (by simpa using hdvd')
    simpa using h
  have hdB : (d : ℤ) ∣ B := by
    have h := (Int.natAbs_dvd_natAbs (a := (d : ℤ)) (b := B)).mp (by simpa using hdvd'')
    simpa using h
  obtain ⟨a', ha'⟩ := hdA
  obtain ⟨b', hb'⟩ := hdB
  let K : AddSubgroup (ZMod N) := AddSubgroup.zmultiples (d : ZMod N)
  haveI : Fintype K := Fintype.ofFinite K
  have hKcard : Fintype.card K = H := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zmultiples,
      ZMod.addOrderOf_coe d (Nat.ne_of_gt hN), Nat.gcd_eq_right hdvd]
    rfl
  have hLval : L = Nat.sqrt H := by
    rw [hL, boxSize, ← hH]
  have hbox : H < (L + 1) * (L + 1) := by
    rw [hLval]
    simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt H
  let φ : Fin (L + 1) × Fin (L + 1) → K := fun x =>
    ⟨((A * (x.1 : ℤ) + B * (x.2 : ℤ) : ℤ) : ZMod N), by
      dsimp only [K]
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨a' * (x.1 : ℤ) + b' * (x.2 : ℤ), ?_⟩
      rw [zsmul_eq_mul]
      push_cast
      rw [ha', hb']
      push_cast
      ring⟩
  have hcard : Fintype.card K < Fintype.card (Fin (L + 1) × Fin (L + 1)) := by
    rw [hKcard]
    simpa using hbox
  obtain ⟨x, y, hxy, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  have hxval : ((A * (x.1 : ℤ) + B * (x.2 : ℤ) : ℤ) : ZMod N) =
      ((A * (y.1 : ℤ) + B * (y.2 : ℤ) : ℤ) : ZMod N) := by
    simpa [φ] using congrArg (fun k : K => (k : ZMod N)) hφ
  have hupper1 : (x.1 : ℕ) ≤ L := Nat.lt_succ_iff.mp x.1.isLt
  have hupper2 : (y.1 : ℕ) ≤ L := Nat.lt_succ_iff.mp y.1.isLt
  have hupper3 : (x.2 : ℕ) ≤ L := Nat.lt_succ_iff.mp x.2.isLt
  have hupper4 : (y.2 : ℕ) ≤ L := Nat.lt_succ_iff.mp y.2.isLt
  refine ⟨(x.1 : ℤ) - (y.1 : ℤ), (x.2 : ℤ) - (y.2 : ℤ), ?_, ?_, ?_, ?_⟩
  · by_cases hu : (x.1 : ℤ) - (y.1 : ℤ) = 0
    · right
      intro hv
      apply hxy
      have h1 : (x.1 : ℤ) = (y.1 : ℤ) := by linarith
      have h2 : (x.2 : ℤ) = (y.2 : ℤ) := by linarith
      exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (Fin.ext (by exact_mod_cast h2))
    · left
      exact hu
  · omega
  · omega
  · have hzero : ((A * ((x.1 : ℤ) - (y.1 : ℤ)) +
        B * ((x.2 : ℤ) - (y.2 : ℤ)) : ℤ) : ZMod N) = 0 := by
      rw [show A * ((x.1 : ℤ) - (y.1 : ℤ)) + B * ((x.2 : ℤ) - (y.2 : ℤ)) =
          (A * (x.1 : ℤ) + B * (x.2 : ℤ)) -
            (A * (y.1 : ℤ) + B * (y.2 : ℤ)) by ring]
      push_cast
      push_cast at hxval
      rw [hxval, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hzero

/-- 退化直线上的最短非零向量长度下界：任何非零整数解都被 `wDegen` 控制。 -/
lemma wDegen_le_max {a b : NatPos} {p q : ℕ}
    (he : 0 < a.1.factorization p) (hf : 0 < b.1.factorization q)
    (hp : 0 < p) (hq : 0 < q) {u v : ℤ}
    (h : (a.1.factorization p : ℤ) * (q : ℤ) * u =
      (b.1.factorization q : ℤ) * (p : ℤ) * v)
    (hne : u ≠ 0 ∨ v ≠ 0) :
    wDegen a b p q ≤ max u.natAbs v.natAbs := by
  let e := a.1.factorization p
  let f := b.1.factorization q
  let α := f * p
  let β := e * q
  let g := β.gcd α
  let α' := α / g
  let β' := β / g
  have hαpos : 0 < α := Nat.mul_pos hf hp
  have hβpos : 0 < β := Nat.mul_pos he hq
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left α hβpos
  have hαdvd : g ∣ α := Nat.gcd_dvd_right β α
  have hβdvd : g ∣ β := Nat.gcd_dvd_left β α
  have hα'pos : 0 < α' := Nat.div_pos (Nat.le_of_dvd hαpos hαdvd) hgpos
  have hβ'pos : 0 < β' := Nat.div_pos (Nat.le_of_dvd hβpos hβdvd) hgpos
  have hcop : Nat.Coprime α' β' := by
    have h := Nat.coprime_div_gcd_div_gcd (m := α) (n := β) (by
      rw [Nat.gcd_comm]
      exact hgpos)
    simpa [α', β', g, Nat.gcd_comm] using h
  have hαcast : (α : ℤ) = (g : ℤ) * (α' : ℤ) := by
    dsimp only [α']
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hαdvd]
  have hβcast : (β : ℤ) = (g : ℤ) * (β' : ℤ) := by
    dsimp only [β']
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hβdvd]
  have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hgpos
  have hdiv : (β' : ℤ) * u = (α' : ℤ) * v := by
    have h' : (g : ℤ) * ((β' : ℤ) * u) = (g : ℤ) * ((α' : ℤ) * v) := by
      have hh : (β : ℤ) * u = (α : ℤ) * v := by
        dsimp [α, β, e, f] at h ⊢
        linear_combination h
      rw [hβcast, hαcast] at hh
      linear_combination hh
    exact mul_left_cancel₀ hgZ h'
  have hα'Z : (α' : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hα'pos
  have hcopZ : IsCoprime (α' : ℤ) (β' : ℤ) := hcop.isCoprime
  have hdvd : (α' : ℤ) ∣ (β' : ℤ) * u := by
    rw [hdiv]
    exact dvd_mul_right _ _
  obtain ⟨t, ht⟩ := hcopZ.dvd_of_dvd_mul_left hdvd
  have hv : v = (β' : ℤ) * t := by
    have h2 : (α' : ℤ) * ((β' : ℤ) * t) = (α' : ℤ) * v := by
      calc (α' : ℤ) * ((β' : ℤ) * t) = (β' : ℤ) * u := by rw [ht]; ring
        _ = (α' : ℤ) * v := hdiv
    exact (mul_left_cancel₀ hα'Z h2).symm
  have htne : t ≠ 0 := by
    intro ht0
    rcases hne with hu | hvne
    · apply hu
      rw [ht, ht0, mul_zero]
    · apply hvne
      rw [hv, ht0, mul_zero]
  have ht1 : 1 ≤ t.natAbs := Int.natAbs_pos.mpr htne
  have huabs : u.natAbs = α' * t.natAbs := by rw [ht, Int.natAbs_mul, Int.natAbs_natCast]
  have hvabs : v.natAbs = β' * t.natAbs := by rw [hv, Int.natAbs_mul, Int.natAbs_natCast]
  have hle1 : α' ≤ u.natAbs := by
    rw [huabs]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hle2 : β' ≤ v.natAbs := by
    rw [hvabs]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hw : wDegen a b p q = max α' β' := by
    simp only [wDegen, α, β, g, α', β', e, f]
  rw [hw]
  exact max_le (le_trans hle1 (Nat.le_max_left _ _))
    (le_trans hle2 (Nat.le_max_right _ _))

/-- 小权重存在定理：由 `e, f, p, q` 与 `c` 侧 gcd 决定的可计算条件，
构造出配平、非退化且成本不超过 `(e+f)⌊√H⌋` 的权重。 -/
theorem exists_small_balanced_weight
    {a b c : NatPos} (hab : a.1.Coprime b.1) (hc : c.1 = a.1 + b.1)
    (ha : 1 < a.1) (hb : 1 < b.1)
    {p q : ℕ} (hpp : p.Prime) (hqq : q.Prime) (hpa : p ∣ a.1) (hqb : q ∣ b.1)
    (hdeg : boxSize (wGcd c) (leftCoeffA a p) (leftCoeffB b q) < wDegen a b p q) :
    ∃ w : ℕ → ℤ,
      weightedArithmeticDerivative w c =
        weightedArithmeticDerivative w a + weightedArithmeticDerivative w b ∧
      (a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a ≠ 0 ∧
      weightedLogSize w a.1 + weightedLogSize w b.1 ≤
        (a.1.factorization p + b.1.factorization q) *
          boxSize (wGcd c) (leftCoeffA a p) (leftCoeffB b q) := by
  have hc1 : 1 < c.1 := by omega
  have hGpos : 0 < wGcd c := wGcd_pos hc1
  have he : 0 < a.1.factorization p := hpp.factorization_pos_of_dvd a.2 hpa
  have hf : 0 < b.1.factorization q := hqq.factorization_pos_of_dvd b.2 hqb
  have hac : a.1.Coprime c.1 := by
    rw [hc, Nat.add_comm]
    exact (Nat.coprime_add_self_right).mpr hab
  have hbc : b.1.Coprime c.1 := by
    rw [hc, Nat.coprime_comm]
    exact (Nat.coprime_add_self_left).mpr hab
  have hpq : p ≠ q := by
    intro hpq
    subst hpq
    exact hpp.ne_one (Nat.eq_one_of_dvd_coprimes hab hpa hqb)
  have hp_mem_a : p ∈ a.1.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpp, hpa, a.2⟩
  have hq_mem_b : q ∈ b.1.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqq, hqb, b.2⟩
  have hp_not_mem_c : p ∉ c.1.primeFactors := by
    intro hpc
    exact hpp.ne_one (Nat.eq_one_of_dvd_coprimes hac hpa (Nat.dvd_of_mem_primeFactors hpc))
  have hq_not_mem_c : q ∉ c.1.primeFactors := by
    intro hqc
    exact hqq.ne_one (Nat.eq_one_of_dvd_coprimes hbc hqb (Nat.dvd_of_mem_primeFactors hqc))
  obtain ⟨u, v, huv, huL, hvL, hdvd⟩ :=
    exists_small_congruence hGpos (leftCoeffA a p) (leftCoeffB b q)
  obtain ⟨t, ht⟩ := hdvd
  obtain ⟨gs, hgs⟩ := exists_cSide_coeffs c
  have hGcast : (wGcd c : ℤ) = cSideGcd c := by
    rw [wGcd, Int.natCast_natAbs, abs_of_nonneg (cSideGcd_nonneg c)]
  let w : ℕ → ℤ := fun r =>
    if r = p then u
    else if r = q then v
    else if r ∈ c.1.primeFactors then t * gs r
    else 0
  have hwzero_a : ∀ r ∈ a.1.primeFactors, r ≠ p → w r = 0 := by
    intro r hr hrp
    have hrq : r ≠ q := by
      intro hrq
      subst hrq
      exact hqq.ne_one (Nat.eq_one_of_dvd_coprimes hab (Nat.dvd_of_mem_primeFactors hr) hqb)
    have hrc : r ∉ c.1.primeFactors := by
      intro hrc
      have hrp' : r.Prime := Nat.prime_of_mem_primeFactors hr
      exact hrp'.ne_one (Nat.eq_one_of_dvd_coprimes hac
        (Nat.dvd_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hrc))
    dsimp only [w]
    rw [if_neg hrp, if_neg hrq, if_neg hrc]
  have hwzero_b : ∀ r ∈ b.1.primeFactors, r ≠ q → w r = 0 := by
    intro r hr hrq
    have hrp : r ≠ p := by
      intro hrp
      subst hrp
      exact hpp.ne_one (Nat.eq_one_of_dvd_coprimes hab hpa
        (Nat.dvd_of_mem_primeFactors hr))
    have hrc : r ∉ c.1.primeFactors := by
      intro hrc
      have hrp' : r.Prime := Nat.prime_of_mem_primeFactors hr
      exact hrp'.ne_one (Nat.eq_one_of_dvd_coprimes hbc
        (Nat.dvd_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hrc))
    dsimp only [w]
    rw [if_neg hrp, if_neg hrq, if_neg hrc]
  have hDa : weightedArithmeticDerivative w a = leftCoeffA a p * u := by
    unfold weightedArithmeticDerivative
    rw [Nat.support_factorization, Finset.sum_eq_single p]
    · dsimp only [w, leftCoeffA]
      rw [if_pos rfl]
      push_cast
      ring
    · intro r hr hrp
      rw [hwzero_a r hr hrp]
      ring
    · intro hpnot
      exact absurd hp_mem_a hpnot
  have hDb : weightedArithmeticDerivative w b = leftCoeffB b q * v := by
    unfold weightedArithmeticDerivative
    rw [Nat.support_factorization, Finset.sum_eq_single q]
    · dsimp only [w, leftCoeffB]
      rw [if_neg (fun hqp : q = p => hpq hqp.symm), if_pos rfl]
      push_cast
      ring
    · intro r hr hrq
      rw [hwzero_b r hr hrq]
      ring
    · intro hqnot
      exact absurd hq_mem_b hqnot
  have hDc : weightedArithmeticDerivative w c =
      leftCoeffA a p * u + leftCoeffB b q * v := by
    unfold weightedArithmeticDerivative
    rw [Nat.support_factorization]
    have hterm : ∀ s ∈ c.1.primeFactors,
        (c.1 / s : ℤ) * (c.1.factorization s : ℤ) * w s =
          t * (((c.1.factorization s * (c.1 / s) : ℕ) : ℤ) * gs s) := by
      intro s hs
      have hsp : s ≠ p := fun h => hp_not_mem_c (h ▸ hs)
      have hsq : s ≠ q := fun h => hq_not_mem_c (h ▸ hs)
      dsimp only [w]
      rw [if_neg hsp, if_neg hsq, if_pos hs]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hgs, ← hGcast, mul_comm, ← ht]
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [hDc, hDa, hDb]
  · have hWfac : (a.1 : ℤ) * weightedArithmeticDerivative w b -
        (b.1 : ℤ) * weightedArithmeticDerivative w a =
        ((a.1 / p : ℕ) : ℤ) * ((b.1 / q : ℕ) : ℤ) *
          ((b.1.factorization q : ℤ) * (p : ℤ) * v -
            (a.1.factorization p : ℤ) * (q : ℤ) * u) := by
      rw [hDa, hDb]
      dsimp only [leftCoeffA, leftCoeffB]
      have haeq : (a.1 : ℤ) = (p : ℤ) * ((a.1 / p : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hpa]
      have hbeq : (b.1 : ℤ) = (q : ℤ) * ((b.1 / q : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hqb]
      rw [haeq, hbeq]
      ring
    rw [hWfac]
    intro hzero
    have h1pos : 0 < a.1 / p :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero a.2) hpa) hpp.pos
    have h2pos : 0 < b.1 / q :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero b.2) hqb) hqq.pos
    have hpos : ((0 : ℤ) < ((a.1 / p : ℕ) : ℤ) * ((b.1 / q : ℕ) : ℤ)) := by
      exact_mod_cast Nat.mul_pos h1pos h2pos
    rcases mul_eq_zero.mp hzero with hzero' | hzero'
    · exact absurd hzero' hpos.ne'
    · have hdegEq : (a.1.factorization p : ℤ) * (q : ℤ) * u =
          (b.1.factorization q : ℤ) * (p : ℤ) * v := by linarith
      have hmax := wDegen_le_max he hf hpp.pos hqq.pos hdegEq huv
      have hmaxle : max u.natAbs v.natAbs ≤
          boxSize (wGcd c) (leftCoeffA a p) (leftCoeffB b q) := max_le huL hvL
      omega
  · have hMa : weightedLogSize w a.1 = a.1.factorization p * u.natAbs := by
      unfold weightedLogSize
      rw [Finset.sum_eq_single p]
      · dsimp only [w]
        rw [if_pos rfl]
      · intro r hr hrp
        rw [hwzero_a r hr hrp]
        simp
      · intro hpnot
        exact absurd hp_mem_a hpnot
    have hMb : weightedLogSize w b.1 = b.1.factorization q * v.natAbs := by
      unfold weightedLogSize
      rw [Finset.sum_eq_single q]
      · dsimp only [w]
        rw [if_neg (fun hqp : q = p => hpq hqp.symm), if_pos rfl]
      · intro r hr hrq
        rw [hwzero_b r hr hrq]
        simp
      · intro hqnot
        exact absurd hq_mem_b hqnot
    rw [hMa, hMb]
    calc a.1.factorization p * u.natAbs + b.1.factorization q * v.natAbs
        ≤ a.1.factorization p * boxSize (wGcd c) (leftCoeffA a p) (leftCoeffB b q) +
            b.1.factorization q * boxSize (wGcd c) (leftCoeffA a p) (leftCoeffB b q) :=
          add_le_add (Nat.mul_le_mul_left _ huL) (Nat.mul_le_mul_left _ hvL)
      _ = (a.1.factorization p + b.1.factorization q) *
            boxSize (wGcd c) (leftCoeffA a p) (leftCoeffB b q) := by ring

/-- 素幂 `q^k` 的 `c` 侧 gcd 为 `k·q^(k-1)`。 -/
lemma cSideGcd_prime_pow {q k : ℕ} (hq : q.Prime) (hk : 0 < k) :
    cSideGcd ⟨q ^ k, pow_ne_zero k hq.ne_zero⟩ = (k * q ^ (k - 1) : ℕ) := by
  unfold cSideGcd
  rw [Nat.primeFactors_pow q (Nat.ne_of_gt hk), hq.primeFactors, Finset.gcd_singleton]
  have hpowN : q ^ k = q * q ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_add, pow_one, mul_comm]
  have hdivN : q ^ k / q = q ^ (k - 1) := by
    rw [hpowN, Nat.mul_div_cancel_left _ hq.pos]
  have harg : ((q ^ k).factorization q * (q ^ k / q) : ℕ) = k * q ^ (k - 1) := by
    rw [hdivN]
    simp [hq.factorization_pow]
  rw [harg, Int.normalize_natCast]

/-- `2 + (q^k − 2) = q^k` 的 `c` 侧模数 `k·q^(k-1)`。 -/
lemma wGcd_prime_pow {q k : ℕ} (hq : q.Prime) (hk : 0 < k) :
    wGcd ⟨q ^ k, pow_ne_zero k hq.ne_zero⟩ = k * q ^ (k - 1) := by
  rw [wGcd, cSideGcd_prime_pow hq hk, Int.natAbs_natCast]

/-- `2 + B = q^k` 族上的可计算非退化条件。 -/
lemma family_hdeg
    {B q k : ℕ} (hB : B.Prime) (hq : q.Prime)
    (hB2 : B + 2 = q ^ k) (hk : 2 ≤ k) (hBodd : Odd B)
    (hcond : Nat.sqrt (k * q ^ (k - 1)) < B) :
    boxSize (wGcd ⟨q ^ k, pow_ne_zero k hq.ne_zero⟩)
        (leftCoeffA ⟨2, by norm_num⟩ 2) (leftCoeffB ⟨B, hB.ne_zero⟩ B) <
      wDegen ⟨2, by norm_num⟩ ⟨B, hB.ne_zero⟩ 2 B := by
  rw [wGcd_prime_pow hq (by omega)]
  have hA : leftCoeffA ⟨2, by norm_num⟩ 2 = 1 := by
    dsimp [leftCoeffA]
    rw [Nat.Prime.factorization_self Nat.prime_two]
    norm_num
  have hBc : leftCoeffB ⟨B, hB.ne_zero⟩ B = 1 := by
    dsimp [leftCoeffB]
    rw [hB.factorization_self]
    have hBZ : (B : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne_zero
    rw [Int.ediv_self hBZ]
    norm_num
  rw [hA, hBc]
  have himg : imageSize (k * q ^ (k - 1)) 1 1 = k * q ^ (k - 1) := by
    simp [imageSize]
  have hbox : boxSize (k * q ^ (k - 1)) 1 1 = Nat.sqrt (k * q ^ (k - 1)) := by
    simp [boxSize, himg]
  rw [hbox]
  have hcop : Nat.Coprime B 2 := Nat.coprime_two_right.mpr hBodd
  have hgcd : Nat.gcd B 2 = 1 := hcop
  have hdeg : wDegen ⟨2, by norm_num⟩ ⟨B, hB.ne_zero⟩ 2 B = B := by
    simp only [wDegen]
    rw [Nat.Prime.factorization_self Nat.prime_two, hB.factorization_self]
    simp only [one_mul]
    rw [hgcd]
    simp only [Nat.div_one]
    exact Nat.max_eq_right hB.two_le
  rw [hdeg]
  exact hcond

open UniqueFactorizationMonoid in
/-- 族 `2 + B = q^k` 上的小权重下游结论：新构造的权重成本不超过
`2⌊√(k q^(k-1))⌋`，并直接代入条件性 abc 界。 -/
theorem family_two_add_prime_pow
    {B q k : ℕ} (hB : B.Prime) (hq : q.Prime)
    (hB2 : B + 2 = q ^ k) (hk : 2 ≤ k) (hBodd : Odd B)
    (hBcop : Nat.Coprime B (q ^ k))
    (hcond : Nat.sqrt (k * q ^ (k - 1)) < B) :
    ∃ w : ℕ → ℤ,
      weightedArithmeticDerivative w ⟨q ^ k, pow_ne_zero k hq.ne_zero⟩ =
        weightedArithmeticDerivative w ⟨2, by norm_num⟩ +
          weightedArithmeticDerivative w ⟨B, hB.ne_zero⟩ ∧
      (2 : ℤ) * weightedArithmeticDerivative w ⟨B, hB.ne_zero⟩ -
        (B : ℤ) * weightedArithmeticDerivative w ⟨2, by norm_num⟩ ≠ 0 ∧
      weightedLogSize w 2 + weightedLogSize w B ≤ 2 * Nat.sqrt (k * q ^ (k - 1)) ∧
      q ^ k ≤ radical (2 * B * q ^ k) * (2 * Nat.sqrt (k * q ^ (k - 1))) := by
  have hB1 : 1 < B := by
    rcases hBodd with ⟨m, hm⟩
    have := hB.two_le
    omega
  have hab : Nat.Coprime 2 B := Nat.coprime_two_left.mpr hBodd
  have hc : (⟨q ^ k, pow_ne_zero k hq.ne_zero⟩ : NatPos).1 =
      (⟨2, by norm_num⟩ : NatPos).1 + (⟨B, hB.ne_zero⟩ : NatPos).1 := by
    show q ^ k = 2 + B
    omega
  have hA : leftCoeffA ⟨2, by norm_num⟩ 2 = 1 := by
    dsimp [leftCoeffA]
    rw [Nat.Prime.factorization_self Nat.prime_two]
    norm_num
  have hBc : leftCoeffB ⟨B, hB.ne_zero⟩ B = 1 := by
    dsimp [leftCoeffB]
    rw [hB.factorization_self]
    have hBZ : (B : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne_zero
    rw [Int.ediv_self hBZ]
    norm_num
  have hboxeq : boxSize (wGcd ⟨q ^ k, pow_ne_zero k hq.ne_zero⟩)
      (leftCoeffA ⟨2, by norm_num⟩ 2) (leftCoeffB ⟨B, hB.ne_zero⟩ B) =
        Nat.sqrt (k * q ^ (k - 1)) := by
    rw [wGcd_prime_pow hq (by omega), hA, hBc]
    simp [boxSize, imageSize]
  obtain ⟨w, hbal, hW, hcost⟩ := exists_small_balanced_weight
    (a := ⟨2, by norm_num⟩) (b := ⟨B, hB.ne_zero⟩)
    (c := ⟨q ^ k, pow_ne_zero k hq.ne_zero⟩)
    hab hc (by norm_num) hB1 Nat.prime_two hB (dvd_refl 2) (dvd_refl B)
    (family_hdeg hB hq hB2 hk hBodd hcond)
  have hcost' : weightedLogSize w 2 + weightedLogSize w B ≤
      2 * Nat.sqrt (k * q ^ (k - 1)) := by
    calc weightedLogSize w 2 + weightedLogSize w B
        ≤ (Nat.factorization 2 2 + B.factorization B) *
            boxSize (wGcd ⟨q ^ k, pow_ne_zero k hq.ne_zero⟩)
              (leftCoeffA ⟨2, by norm_num⟩ 2) (leftCoeffB ⟨B, hB.ne_zero⟩ B) := hcost
      _ = 2 * Nat.sqrt (k * q ^ (k - 1)) := by
        rw [Nat.Prime.factorization_self Nat.prime_two, hB.factorization_self, hboxeq]
  have habc := abc_le_radical_mul_weightedLogSize (w := w)
    (a := ⟨2, by norm_num⟩) (b := ⟨B, hB.ne_zero⟩)
    (c := ⟨q ^ k, pow_ne_zero k hq.ne_zero⟩) hab hBcop hc hbal hW
  refine ⟨w, hbal, hW, hcost', ?_⟩
  calc q ^ k = (⟨q ^ k, pow_ne_zero k hq.ne_zero⟩ : NatPos).1 := rfl
    _ ≤ radical (2 * B * q ^ k) * (weightedLogSize w 2 + weightedLogSize w B) := habc
    _ ≤ radical (2 * B * q ^ k) * (2 * Nat.sqrt (k * q ^ (k - 1))) :=
        Nat.mul_le_mul_left _ hcost'

open UniqueFactorizationMonoid in
/-- 具体实例 `2 + 7 = 9`：新权重成本不超过 `4`，并给出 abc 界。 -/
theorem example_two_seven_nine :
    ∃ w : ℕ → ℤ,
      weightedArithmeticDerivative w ⟨9, by norm_num⟩ =
        weightedArithmeticDerivative w ⟨2, by norm_num⟩ +
          weightedArithmeticDerivative w ⟨7, by norm_num⟩ ∧
      (2 : ℤ) * weightedArithmeticDerivative w ⟨7, by norm_num⟩ -
        (7 : ℤ) * weightedArithmeticDerivative w ⟨2, by norm_num⟩ ≠ 0 ∧
      weightedLogSize w 2 + weightedLogSize w 7 ≤ 4 ∧
      (9 : ℕ) ≤ radical (2 * 7 * 9) * 4 := by
  obtain ⟨w, hbal, hW, hcost, habc⟩ := family_two_add_prime_pow
    (B := 7) (q := 3) (k := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num [Nat.sqrt])
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · simpa using hbal
  · simpa using hW
  · norm_num [Nat.sqrt] at hcost ⊢
    exact hcost
  · norm_num [Nat.sqrt] at habc ⊢
    exact habc

/-- 计划中双素数配平构造在本例的权重：`w(2)=6, w(3)=1`。 -/
def oldWeight : ℕ → ℤ := fun r => if r = 2 then 6 else if r = 3 then 1 else 0

lemma oldWeight_balanced :
    weightedArithmeticDerivative oldWeight ⟨9, by norm_num⟩ =
      weightedArithmeticDerivative oldWeight ⟨2, by norm_num⟩ +
        weightedArithmeticDerivative oldWeight ⟨7, by norm_num⟩ := by
  have h9 := weightedArithmeticDerivative_prime_pow oldWeight (p := 3) (k := 2)
    Nat.prime_three (by norm_num)
  have h2 := weightedArithmeticDerivative_prime oldWeight Nat.prime_two
  have h7 := weightedArithmeticDerivative_prime oldWeight (p := 7) (by norm_num)
  rw [show (⟨9, by norm_num⟩ : NatPos) = ⟨3 ^ 2, by norm_num⟩ from
    Subtype.ext (by norm_num)]
  rw [h9, h2, h7]
  norm_num [oldWeight]

lemma oldWeight_wronskian :
    (2 : ℤ) * weightedArithmeticDerivative oldWeight ⟨7, by norm_num⟩ -
      (7 : ℤ) * weightedArithmeticDerivative oldWeight ⟨2, by norm_num⟩ ≠ 0 := by
  have h2 := weightedArithmeticDerivative_prime oldWeight Nat.prime_two
  have h7 := weightedArithmeticDerivative_prime oldWeight (p := 7) (by norm_num)
  rw [h7, h2]
  norm_num [oldWeight]

lemma oldWeight_cost : weightedLogSize oldWeight 2 + weightedLogSize oldWeight 7 = 6 := by
  rw [weightedLogSize_prime oldWeight Nat.prime_two,
    weightedLogSize_prime oldWeight (p := 7) (by norm_num)]
  norm_num [oldWeight]

/-- 在 `2 + 7 = 9` 上，新构造的成本上界 `4` 严格小于旧双素数构造的成本 `6`。 -/
theorem example_new_cost_lt_old :
    (∃ w : ℕ → ℤ, weightedLogSize w 2 + weightedLogSize w 7 ≤ 4) ∧
      weightedLogSize oldWeight 2 + weightedLogSize oldWeight 7 = 6 ∧ (4 : ℕ) < 6 := by
  refine ⟨?_, oldWeight_cost, by norm_num⟩
  obtain ⟨w, _, _, hcost, _⟩ := example_two_seven_nine
  exact ⟨w, hcost⟩

end FormalDerivative
