import FormalDerivativeParity.Problems.F3KloostermanWeightSum

/-!
# 块37：Euler 乘积层——权重完全乘性与 $K$ 的递推

线性层收尾第二步（块36 之后）：把纸面链条
$$\exp\Bigl(\sum_{n\ge1}K_n\frac{z^n}{n}\Bigr)=\prod_{P\ \mathrm{irr},\,P\ne T}
(1-w(P)z^{\deg P})^{-1}=\sum_f w(f)z^{\deg f}=1-z+3z^2$$
机器化。本模块分步：

1. **完全乘性**（`kloostermanWeight_mul`）：首一、次数 $\ge1$、常数项非零的
   $f,g$ 满足 $w(fg)=w(f)\,w(g)$——根和与逆根和都按因子相加；
2. **按极小多项式分组**（`kloostermanSum_eq_tildeK`）：用块35的纤维定理把
   $K_m=\sum_{t\ne0}\psi(\operatorname{Tr}(t+t^{-1}))$ 写成
   $\widetilde K_m=\sum_{d\mid m}\sum_{\deg P=d}d\,w(P)^{m/d}$；
3. **主恒等式**（`master_identity`）：$n\,W_n=\sum_{m=1}^n\widetilde K_m W_{n-m}$，
   其中 $W_0=1$、$W_n$ 为块36的权重和。由块36的 $W_1=-1,W_2=3,W_{\ge3}=0$
   读出 $K_1=-1,K_2=5$ 与 $n\ge3$ 时 $K_n=K_{n-1}-3K_{n-2}$，
   进而 $|K_n|\le2\cdot3^{n/2}$（特征根 $\frac{1\pm\sqrt{-11}}2$ 模 $\sqrt3$）。
-/

open Polynomial Finset.HasAntidiagonal

set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace FormalDerivativeParity

attribute [local instance] Classical.propDecidable

section CompleteMultiplicative

private lemma coeff_zero_mul {f g : (ZMod 3)[X]} :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [coeff_mul]
  have hant : antidiagonal 0 = ({(0, 0)} : Finset (ℕ × ℕ)) := by decide
  rw [hant, Finset.sum_singleton]

private lemma coeff_one_mul {f g : (ZMod 3)[X]} :
    (f * g).coeff 1 = f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1 := by
  rw [coeff_mul]
  have hant : antidiagonal 1 = ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) := by decide
  rw [hant, Finset.sum_pair (by decide : ((0, 1) : ℕ × ℕ) ≠ (1, 0))]
  exact add_comm _ _

/-- 首一乘积的次首项系数：$(fg)_{d+e-1}=f_{d-1}+g_{e-1}$。 -/
private lemma coeff_subleading_mul {f g : (ZMod 3)[X]} (hf : f.Monic) (hg : g.Monic)
    (hd : 1 ≤ f.natDegree) (he : 1 ≤ g.natDegree) :
    (f * g).coeff (f.natDegree + g.natDegree - 1) =
      f.coeff (f.natDegree - 1) + g.coeff (g.natDegree - 1) := by
  classical
  rw [coeff_mul]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (antidiagonal (f.natDegree + g.natDegree - 1))
    (fun x => x.1 ≤ f.natDegree ∧ x.2 ≤ g.natDegree)
    (fun x => f.coeff x.1 * g.coeff x.2)
  have hzero : ∑ x ∈ (antidiagonal (f.natDegree + g.natDegree - 1)).filter
      (fun x => ¬(x.1 ≤ f.natDegree ∧ x.2 ≤ g.natDegree)),
      f.coeff x.1 * g.coeff x.2 = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hsum : x.1 + x.2 = f.natDegree + g.natDegree - 1 :=
      (mem_antidiagonal (A := ℕ)).mp (Finset.mem_filter.mp hx).1
    have hneg : ¬(x.1 ≤ f.natDegree ∧ x.2 ≤ g.natDegree) := (Finset.mem_filter.mp hx).2
    by_cases hle1 : x.1 ≤ f.natDegree
    · have hle2 : ¬(x.2 ≤ g.natDegree) := fun h => hneg ⟨hle1, h⟩
      rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hle2), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hle1), zero_mul]
  rw [← hsplit, hzero, add_zero]
  have hfilter : (antidiagonal (f.natDegree + g.natDegree - 1)).filter
      (fun x => x.1 ≤ f.natDegree ∧ x.2 ≤ g.natDegree) =
      ({(f.natDegree, g.natDegree - 1), (f.natDegree - 1, g.natDegree)} :
        Finset (ℕ × ℕ)) := by
    apply Finset.ext
    intro x
    cases x with
    | mk a b =>
      simp only [mem_antidiagonal, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hsum, hle1, hle2⟩
        have hx1 : a = f.natDegree ∨ a = f.natDegree - 1 := by omega
        rcases hx1 with h | h
        · left
          exact ⟨h, by omega⟩
        · right
          exact ⟨h, by omega⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · refine ⟨by omega, by omega, ?_⟩
          omega
        · refine ⟨by omega, by omega, ?_⟩
          omega
  rw [hfilter]
  rw [Finset.sum_pair (show ((f.natDegree, g.natDegree - 1) : ℕ × ℕ) ≠
      (f.natDegree - 1, g.natDegree) from fun h => by
        simp at h
        omega)]
  simp only [Prod.mk.eta, hf.coeff_natDegree, hg.coeff_natDegree, one_mul, mul_one]
  exact add_comm _ _

/-- **权重完全乘性**：首一、次数 $\ge1$、常数项非零时 $w(fg)=w(f)w(g)$。 -/
theorem kloostermanWeight_mul {f g : (ZMod 3)[X]} (hf : f.Monic) (hg : g.Monic)
    (hd : 1 ≤ f.natDegree) (he : 1 ≤ g.natDegree)
    (h0 : f.coeff 0 ≠ 0) (h1 : g.coeff 0 ≠ 0) :
    kloostermanWeight (f * g) = kloostermanWeight f * kloostermanWeight g := by
  unfold kloostermanWeight
  have hfg : (f * g).coeff 0 ≠ 0 := by
    rw [coeff_zero_mul]
    exact mul_ne_zero h0 h1
  rw [Monic.natDegree_mul hf hg, coeff_subleading_mul hf hg hd he,
    coeff_one_mul, coeff_zero_mul]
  rw [show (-(f.coeff (f.natDegree - 1) + g.coeff (g.natDegree - 1)) -
        (f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1) *
          (f.coeff 0 * g.coeff 0)⁻¹)
      = (-(f.coeff (f.natDegree - 1)) - f.coeff 1 * (f.coeff 0)⁻¹) +
        (-(g.coeff (g.natDegree - 1)) - g.coeff 1 * (g.coeff 0)⁻¹) from by
    field_simp [h0, h1, hfg]
    ring]
  rw [psi_add]

end CompleteMultiplicative

section FiberGrouping

/-- $\mathbb F_{3^m}$（本模块自用的展开写法，与 `F3LinearClosure.L3` 可约化相等）。 -/
private abbrev E3 (m : ℕ) := FiniteField.Extension (ZMod 3) 3 m

/-- 首一 $d$ 次、常数项非零的不可约多项式集合。 -/
noncomputable def irredMonicPoly (d : ℕ) : Finset ((ZMod 3)[X]) :=
  Finset.image Subtype.val
    (Finset.filter
      (fun p : {q : (ZMod 3)[X] // q.Monic ∧ q.natDegree = d} =>
        p.1.coeff 0 ≠ 0 ∧ Irreducible p.1)
      (Finset.univ : Finset {q : (ZMod 3)[X] // q.Monic ∧ q.natDegree = d}))

theorem mem_irredMonicPoly {d : ℕ} {P : (ZMod 3)[X]} :
    P ∈ irredMonicPoly d ↔
      P.Monic ∧ P.natDegree = d ∧ P.coeff 0 ≠ 0 ∧ Irreducible P := by
  classical
  unfold irredMonicPoly
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨Q, hQ⟩, ⟨h0, hirr⟩, rfl⟩
    exact ⟨hQ.1, hQ.2, h0, hirr⟩
  · rintro ⟨hmonic, hdeg, h0, hirr⟩
    exact ⟨⟨P, hmonic, hdeg⟩, ⟨h0, hirr⟩, rfl⟩

/-- 分裂多项式（在扩域上）有根。 -/
private lemma exists_aeval_eq_zero_of_splits {A : Type*} [Field A] [Algebra (ZMod 3) A]
    {f : (ZMod 3)[X]} (hmonic : f.Monic) (hf : Splits (f.map (algebraMap (ZMod 3) A)))
    (hd : 0 < f.natDegree) : ∃ x : A, f.aeval x = 0 := by
  classical
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset.mp hf
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    omega
  have hfinj : Function.Injective (algebraMap (ZMod 3) A) :=
    (algebraMap (ZMod 3) A).injective
  have hlc : (f.map (algebraMap (ZMod 3) A)).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_map (algebraMap (ZMod 3) A), Monic.leadingCoeff hmonic, map_one]
    exact one_ne_zero
  have hne : m ≠ 0 := by
    intro hz
    rw [hz, Multiset.map_zero, Multiset.prod_zero, mul_one] at hm
    have hdeg : f.natDegree = 0 := by
      rw [← natDegree_map (algebraMap (ZMod 3) A), hm, natDegree_C _]
    omega
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  use a
  have hmap : (m.map (X - C ·)).map (eval a) = m.map (fun b => a - b) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => by
      rw [Function.comp_apply, eval_sub, eval_X, eval_C]
  rw [aeval_def, eval₂_eq_eval_map, hm, leadingCoeff_map (algebraMap (ZMod 3) A),
    Monic.leadingCoeff hmonic, map_one, C_1, one_mul, eval_multiset_prod, hmap,
    Multiset.prod_eq_zero_iff]
  exact Multiset.mem_map.mpr ⟨a, ha, by simp⟩

/-- 不可约 $P$、$\deg P\mid m$、$P(0)\ne0$ ⟹ $P$ 在 $\mathbb F_{3^m}$ 中有非零根。 -/
private lemma exists_root_irreducible {m : ℕ} [NeZero m] [Fintype (E3 m)]
    {P : (ZMod 3)[X]} (hmonic : P.Monic) (hirr : Irreducible P) (hdvd : P.natDegree ∣ m)
    (h0 : P.coeff 0 ≠ 0) : ∃ t : E3 m, P.aeval t = 0 ∧ t ≠ 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hcard : Nat.card (ZMod 3) = 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hpos : 0 < P.natDegree := by
    refine Nat.pos_of_ne_zero (fun h => ?_)
    rw [eq_C_of_natDegree_eq_zero h] at hirr
    exact hirr.not_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr h0))
  have hdvdX : P ∣ X ^ Nat.card (ZMod 3) ^ m - X :=
    (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := m)).mp hdvd
  have hcardE : Fintype.card (E3 m) = 3 ^ m := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, hcard]
  have hpow : Nat.card (ZMod 3) ^ m = 3 ^ m := by rw [hcard]
  have hdvdE : P ∣ X ^ Fintype.card (E3 m) - X := by
    rw [hcardE, ← hpow]
    exact hdvdX
  have hbig : (X : (ZMod 3)[X]) ^ Fintype.card (E3 m) - X ≠ 0 := by
    rw [hcardE]
    exact X_pow_sub_X_ne_zero (Nat.one_lt_pow (NeZero.ne m) (by norm_num))
  haveI : IsSplittingField (ZMod 3) (E3 m) (X ^ Fintype.card (E3 m) - X) :=
    FiniteField.isSplittingField_sub (E3 m) (ZMod 3)
  have hbig' : ((X : (ZMod 3)[X]) ^ Fintype.card (E3 m) - X).map
      (algebraMap (ZMod 3) (E3 m)) ≠ 0 :=
    map_ne_zero hbig
  have hdvdE' : P.map (algebraMap (ZMod 3) (E3 m)) ∣
      ((X : (ZMod 3)[X]) ^ Fintype.card (E3 m) - X).map (algebraMap (ZMod 3) (E3 m)) :=
    map_dvd (algebraMap (ZMod 3) (E3 m)) hdvdE
  have hsplit : Splits (P.map (algebraMap (ZMod 3) (E3 m))) :=
    (IsSplittingField.splits (E3 m) ((X : (ZMod 3)[X]) ^ Fintype.card (E3 m) - X)).of_dvd
      hbig' hdvdE'
  obtain ⟨t₀, ht₀⟩ := exists_aeval_eq_zero_of_splits (A := E3 m) (f := P) hmonic hsplit hpos
  exact ⟨t₀, ht₀, by
    intro h
    rw [h, aeval_def, eval₂_eq_eval_map, ← coeff_zero_eq_eval_zero, coeff_map] at ht₀
    have h2 : (algebraMap (ZMod 3) (E3 m)) (P.coeff 0) =
        (algebraMap (ZMod 3) (E3 m)) 0 := by
      rw [(algebraMap (ZMod 3) (E3 m)).map_zero]
      exact ht₀
    exact h0 ((algebraMap (ZMod 3) (E3 m)).injective h2)⟩

/-- $\widetilde K_m=\sum_{d\mid m}\sum_{P}d\,w(P)^{m/d}$（$P$ 遍历首一不可约、
$\deg P=d$、常数项非零的多项式）。 -/
noncomputable def tildeKloostermanSum (m : ℕ) : ℂ :=
  ∑ d ∈ m.divisors, ∑ P ∈ irredMonicPoly d, (d : ℂ) * kloostermanWeight P ^ (m / d)

/-- **按极小多项式分组**：$K_m=\widetilde K_m$。 -/
theorem kloostermanSum_eq_tildeK (m : ℕ) [NeZero m] [Fintype (E3 m)] (hm : 0 < m) :
    kloostermanSum m = tildeKloostermanSum m := by
  classical
  have hmem : ∀ t ∈ (Finset.univ : Finset (E3 m)).erase 0,
      minpoly (ZMod 3) t ∈ m.divisors.biUnion irredMonicPoly := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have hdvd : (minpoly (ZMod 3) t).natDegree ∣ m := natDegree_minpoly_dvd t
    have hne : (minpoly (ZMod 3) t).natDegree ≠ 0 := by
      intro h
      have hirr := minpoly.irreducible (IsIntegral.of_finite (ZMod 3) t)
      rw [eq_C_of_natDegree_eq_zero h] at hirr
      exact hirr.not_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (coeff_zero_minpoly_ne_zero t ht0)))
    refine Finset.mem_biUnion.mpr ⟨(minpoly (ZMod 3) t).natDegree,
      Nat.mem_divisors.mpr ⟨hdvd, NeZero.ne m⟩, ?_⟩
    rw [mem_irredMonicPoly]
    exact ⟨minpoly.monic (IsIntegral.of_finite (ZMod 3) t), rfl,
      coeff_zero_minpoly_ne_zero t ht0, minpoly.irreducible (IsIntegral.of_finite (ZMod 3) t)⟩
  have hfib : ∀ P ∈ m.divisors.biUnion irredMonicPoly,
      ∑ t ∈ ((Finset.univ : Finset (E3 m)).erase 0).filter
          (fun t => minpoly (ZMod 3) t = P),
        psi (Algebra.trace (ZMod 3) (E3 m) (t + t⁻¹)) =
        (P.natDegree : ℂ) * kloostermanWeight P ^ (m / P.natDegree) := by
    intro P hP
    obtain ⟨d, hd, hmemP⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hmonic, hdeg, h0, hirr⟩ := mem_irredMonicPoly.mp hmemP
    have hdvdP : P.natDegree ∣ m := by
      rw [hdeg]
      exact (Nat.mem_divisors.mp hd).1
    obtain ⟨t₀, ht₀, ht₀ne⟩ := exists_root_irreducible hmonic hirr hdvdP h0
    have hminpoly : P = minpoly (ZMod 3) t₀ :=
      minpoly.eq_of_irreducible_of_monic hirr ht₀ hmonic
    have hfilter : ((Finset.univ : Finset (E3 m)).erase 0).filter
        (fun t => minpoly (ZMod 3) t = P) =
        ((Finset.univ : Finset (E3 m)).erase 0).filter
          (fun γ => minpoly (ZMod 3) γ = minpoly (ZMod 3) t₀) := by
      refine Finset.filter_congr ?_
      intro t _
      exact ⟨fun h => h.trans hminpoly, fun h => h.trans hminpoly.symm⟩
    rw [hfilter, kloostermanSum_fiber_total hm t₀ ht₀ne, ← hminpoly, hdeg]
  have hdisj : Set.PairwiseDisjoint (↑(m.divisors) : Set ℕ) irredMonicPoly := by
    intro d₁ hd₁ d₂ hd₂ hne
    show Disjoint (irredMonicPoly d₁) (irredMonicPoly d₂)
    rw [Finset.disjoint_left]
    intro P h1 h2
    exact hne ((mem_irredMonicPoly.mp h1).2.1.symm.trans (mem_irredMonicPoly.mp h2).2.1)
  unfold tildeKloostermanSum
  calc kloostermanSum m
      = ∑ t ∈ (Finset.univ : Finset (E3 m)).erase 0,
          psi (Algebra.trace (ZMod 3) (E3 m) (t + t⁻¹)) := rfl
    _ = ∑ P ∈ m.divisors.biUnion irredMonicPoly, ∑ t ∈
          ((Finset.univ : Finset (E3 m)).erase 0).filter
            (fun t => minpoly (ZMod 3) t = P),
          psi (Algebra.trace (ZMod 3) (E3 m) (t + t⁻¹)) :=
        (Finset.sum_fiberwise_of_maps_to hmem
          (fun t => psi (Algebra.trace (ZMod 3) (E3 m) (t + t⁻¹)))).symm
    _ = ∑ P ∈ m.divisors.biUnion irredMonicPoly,
          (P.natDegree : ℂ) * kloostermanWeight P ^ (m / P.natDegree) :=
        Finset.sum_congr rfl (fun P hP => hfib P hP)
    _ = ∑ d ∈ m.divisors, ∑ P ∈ irredMonicPoly d,
          (P.natDegree : ℂ) * kloostermanWeight P ^ (m / P.natDegree) :=
        Finset.sum_biUnion hdisj
    _ = ∑ d ∈ m.divisors, ∑ P ∈ irredMonicPoly d,
          (d : ℂ) * kloostermanWeight P ^ (m / d) :=
        Finset.sum_congr rfl fun d hd =>
          Finset.sum_congr rfl fun P hP => by
            rw [(mem_irredMonicPoly.mp hP).2.1]

end FiberGrouping

section MasterIdentity

/-- 扩展权重：$w_1(1)=1$、否则 $w_1=w$（使空乘积约定成立）。 -/
noncomputable def kloostermanWeight1 (P : (ZMod 3)[X]) : ℂ :=
  if P = 1 then 1 else kloostermanWeight P

theorem kloostermanWeight1_one : kloostermanWeight1 1 = 1 := by
  unfold kloostermanWeight1
  exact if_pos rfl

theorem kloostermanWeight1_ne_one {P : (ZMod 3)[X]} (hP : P ≠ 1) :
    kloostermanWeight1 P = kloostermanWeight P := by
  unfold kloostermanWeight1
  exact if_neg hP

private lemma natDegree_pos_of_monic_ne_one {f : (ZMod 3)[X]} (hf : f.Monic) (h1 : f ≠ 1) :
    1 ≤ f.natDegree := by
  classical
  refine Nat.pos_of_ne_zero (fun h => h1 ?_)
  have ha : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero h
  have hlc : f.coeff 0 = 1 := by
    have h1' := congrArg leadingCoeff ha
    rw [leadingCoeff_C, Monic.leadingCoeff hf] at h1'
    exact h1'.symm
  rw [ha, hlc, C_1]

/-- $w_1$ 在首一、常数项非零的多项式上完全乘性（含零次情形）。 -/
theorem kloostermanWeight1_mul {f g : (ZMod 3)[X]} (hf : f.Monic) (hg : g.Monic)
    (h0 : f.coeff 0 ≠ 0) (h1 : g.coeff 0 ≠ 0) :
    kloostermanWeight1 (f * g) = kloostermanWeight1 f * kloostermanWeight1 g := by
  classical
  rcases eq_or_ne f 1 with rfl | hf1
  · rw [one_mul, kloostermanWeight1_one, one_mul]
  · rcases eq_or_ne g 1 with rfl | hg1
    · rw [mul_one, kloostermanWeight1_one, mul_one]
    · have hfg : f * g ≠ 1 := by
        intro h
        have hsum : f.natDegree + g.natDegree = 0 := by
          rw [← Monic.natDegree_mul hf hg, h, natDegree_one]
        have hfp : 1 ≤ f.natDegree := natDegree_pos_of_monic_ne_one hf hf1
        omega
      rw [kloostermanWeight1_ne_one hf1, kloostermanWeight1_ne_one hg1,
        kloostermanWeight1_ne_one hfg,
        kloostermanWeight_mul hf hg (natDegree_pos_of_monic_ne_one hf hf1)
          (natDegree_pos_of_monic_ne_one hg hg1) h0 h1]

/-- 首一、常数项非零因子的多重集乘积：$w_1(\prod m)=\prod_{q\in m} w_1(q)$。 -/
private lemma prod_kloostermanWeight1 {m : Multiset ((ZMod 3)[X])}
    (hm : ∀ q ∈ m, q.Monic ∧ q.coeff 0 ≠ 0) :
    kloostermanWeight1 m.prod = (m.map kloostermanWeight1).prod := by
  classical
  induction m using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero, kloostermanWeight1_one]
  | cons a m ih =>
    have ha := hm a (Multiset.mem_cons_self a m)
    have hm' : ∀ q ∈ m, q.Monic ∧ q.coeff 0 ≠ 0 :=
      fun q hq => hm q (Multiset.mem_cons.mpr (Or.inr hq))
    have hmp : m.prod.Monic := by
      have := monic_multiset_prod_of_monic m id fun q hq => (hm' q hq).1
      rwa [Multiset.map_id] at this
    have hmp0 : m.prod.coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero, eval_multiset_prod]
      intro hz
      obtain ⟨x, hx, hy0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
      rw [← coeff_zero_eq_eval_zero] at hy0
      exact (hm' x hx).2 hy0
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, ← ih hm',
      ← kloostermanWeight1_mul ha.1 hmp ha.2 hmp0]

/-- $w_1(q^e)=w_1(q)^e$（$q$ 首一、常数项非零）。 -/
private lemma kloostermanWeight1_pow {q : (ZMod 3)[X]} (hq : q.Monic) (hq0 : q.coeff 0 ≠ 0)
    (e : ℕ) : kloostermanWeight1 (q ^ e) = kloostermanWeight1 q ^ e := by
  classical
  induction e with
  | zero => rw [pow_zero, kloostermanWeight1_one, pow_zero]
  | succ e ih =>
    have hp0 : (q ^ e).coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
      exact pow_ne_zero _ (hq0)
    rw [pow_succ', kloostermanWeight1_mul hq (hq.pow e) hq0 hp0, ih, pow_succ']

/-- 因子分解权重恒等式：$f\in$ 首一 $n$ 次（$n\ge1$）常数项非零 ⟹
$w(f)=\prod_{q\in \mathrm{normalizedFactors}\,f} w_1(q)$。 -/
theorem weight_eq_prod_normalizedFactors {n : ℕ} [NeZero n] {f : (ZMod 3)[X]}
    (hf : f ∈ monicNonzeroConstPoly n) :
    kloostermanWeight f =
      ((UniqueFactorizationMonoid.normalizedFactors f).map kloostermanWeight1).prod := by
  classical
  obtain ⟨hmonic, hdeg, h0⟩ := (mem_monicNonzeroConstPoly (f := f)).mp hf
  have hne1 : f ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hdeg
    exact NeZero.ne n hdeg.symm
  have hprod : f = (UniqueFactorizationMonoid.normalizedFactors f).prod := by
    have := Polynomial.leadingCoeff_mul_prod_normalizedFactors f
    rw [Monic.leadingCoeff hmonic, C_1, one_mul] at this
    exact this.symm
  have hfac : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors f,
      q.Monic ∧ q.coeff 0 ≠ 0 := by
    intro q hq
    obtain ⟨_, hqmonic, hdvd⟩ :=
      (Polynomial.mem_normalizedFactors_iff (Monic.ne_zero hmonic)).mp hq
    refine ⟨hqmonic, ?_⟩
    obtain ⟨r, hr⟩ := hdvd
    have h0f : f.coeff 0 ≠ 0 := h0
    rw [hr, coeff_zero_mul] at h0f
    exact (mul_ne_zero_iff.mp h0f).1
  rw [← kloostermanWeight1_ne_one hne1]
  conv_lhs => rw [hprod]
  rw [prod_kloostermanWeight1 hfac]

end MasterIdentity

-- 公理审计
#print axioms kloostermanWeight_mul
#print axioms kloostermanSum_eq_tildeK
#print axioms kloostermanWeight1_mul
#print axioms weight_eq_prod_normalizedFactors

end FormalDerivativeParity
