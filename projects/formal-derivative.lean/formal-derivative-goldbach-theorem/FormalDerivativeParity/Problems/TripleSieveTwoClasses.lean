import FormalDerivativeParity.Problems.TripleSpaceSieve
import FormalDerivativeParity.Problems.CubeLocalTwoClasses
import FormalDerivativeParity.Problems.CubeSieveCRT

/-!
# 三元组空间中的双类乘积筛

`CubeLocalTwoClasses` 给出单个模数上“两半都不被整除”的局部因子；
`CubeSieveInclusionExclusion` 给出单类情形的一般乘积公式。本模块把两者合起来，
在三元组空间里证明**双类**的精确乘积公式。

对有限个两两不同的首一不可约模 `S`（`∑ deg L ≤ h`）与常数 `t₁,t₂`，
在 `deg A < h` 的样本里同时避开
`L ∣ A³ - t₁` 与 `L ∣ A³ - t₂` 的个数恰为

`3 ^ (h - ∑ deg L) * ∏_{L∈S} (3 ^ deg L - (1 if L ∣ t₁ - t₂ else 2))`.

证明把 `A` 按规范剩余 `A³ %ₘ L` 分到样本空间 `∏_L degreeLT (deg L)` 的纤维里：
每条纤维的大小由 `card_bad_cube_prod` 精确给出 `3 ^ (h - ∑ deg L)`，
允许的剩余组数由 `card_good_residue` 逐坐标相乘得到。

代入 `t₁ = -(X B³ + X² C³)`、`t₂ = H³ - X B³ - X² C³`，再对 `(B,C)` 求和，
得到三元组计数 `card_good_cubeTriple_eq`：两半同时避开 `S` 的三元组数等于

`3 ^ (3h - 1 - ∑ deg L) * ∏_{L∈S} (3 ^ deg L - (1 if L ∣ H³ else 2))`。

这是“小因子截断筛”的精确计数形式：只要总模数次数不超过样本预算，
筛法没有误差项。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators Classical

/-- 模首一 `L` 的规范剩余 `c %ₘ L` 属于 `degreeLT (deg L)`。 -/
theorem modByMonic_mem_degreeLT {L c : (ZMod 3)[X]} (hL : L.Monic) :
    c %ₘ L ∈ Polynomial.degreeLT (ZMod 3) L.natDegree := by
  rw [mem_degreeLT]
  have h := degree_modByMonic_lt c hL
  rwa [degree_eq_natDegree hL.ne_zero] at h

/-- 两个次数都小于 `deg L` 的多项式若模 `L` 同余，则相等。 -/
theorem eq_of_dvd_sub_of_mem_degreeLT {L r s : (ZMod 3)[X]} (hL : L.Monic)
    (hr : r ∈ Polynomial.degreeLT (ZMod 3) L.natDegree)
    (hs : s ∈ Polynomial.degreeLT (ZMod 3) L.natDegree) (hdvd : L ∣ r - s) : r = s := by
  have hdeg : (r - s).degree < L.degree := by
    rw [degree_eq_natDegree hL.ne_zero]
    exact lt_of_le_of_lt (degree_sub_le _ _)
      (max_lt (mem_degreeLT.mp hr) (mem_degreeLT.mp hs))
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd hdeg)

/-- 模 `L` 的剩余替换保持整除关系。 -/
theorem dvd_modByMonic_sub_iff {L p c : (ZMod 3)[X]} :
    L ∣ p %ₘ L - c ↔ L ∣ p - c := by
  constructor
  · intro h
    have h1 : L ∣ p - p %ₘ L := by
      have h' : L ∣ -(p - p %ₘ L) := by
        convert dvd_modByMonic_sub p L using 1
        ring
      exact dvd_neg.mp h'
    have heq : p - c = (p - p %ₘ L) + (p %ₘ L - c) := by ring
    rw [heq]
    exact dvd_add h1 h
  · intro h
    have h1 : L ∣ p %ₘ L - p := dvd_modByMonic_sub p L
    have heq : p %ₘ L - c = (p %ₘ L - p) + (p - c) := by ring
    rw [heq]
    exact dvd_add h1 h

/-- 有限类型里避开一个或两个点的元素个数。 -/
theorem card_degreeLT_ne_two {e : ℕ} (a b : Polynomial.degreeLT (ZMod 3) e) :
    Nat.card {r : Polynomial.degreeLT (ZMod 3) e // r ≠ a ∧ r ≠ b}
      = 3 ^ e - (if a = b then 1 else 2) := by
  classical
  have hset : (Finset.univ.filter (fun r : Polynomial.degreeLT (ZMod 3) e => r ≠ a ∧ r ≠ b))
      = Finset.univ \ ({a, b} : Finset (Polynomial.degreeLT (ZMod 3) e)) := by
    ext r
    simp
  have hcard : Nat.card {r : Polynomial.degreeLT (ZMod 3) e // r ≠ a ∧ r ≠ b}
      = (Finset.univ \ ({a, b} : Finset (Polynomial.degreeLT (ZMod 3) e))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset]
  rw [hcard]
  have hsub : ({a, b} : Finset (Polynomial.degreeLT (ZMod 3) e)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have h := Finset.card_sdiff_add_card_eq_card hsub
  have huniv : (Finset.univ : Finset (Polynomial.degreeLT (ZMod 3) e)).card = 3 ^ e := by
    rw [Finset.card_univ]
    exact card_degreeLT e
  rw [huniv] at h
  by_cases hab : a = b
  · rw [if_pos hab]
    have hpair : ({a, b} : Finset (Polynomial.degreeLT (ZMod 3) e)).card = 1 := by
      rw [hab]
      simp
    rw [hpair] at h
    omega
  · rw [if_neg hab]
    have hpair : ({a, b} : Finset (Polynomial.degreeLT (ZMod 3) e)).card = 2 :=
      Finset.card_pair hab
    rw [hpair] at h
    omega

/-- 单个模数的双类剩余计数：避开 `t₁,t₂` 两个目标类的剩余个数。 -/
theorem card_good_residue {L t₁ t₂ : (ZMod 3)[X]} (hL : L.Monic) :
    Nat.card {r : Polynomial.degreeLT (ZMod 3) L.natDegree //
        ¬ L ∣ (r : (ZMod 3)[X]) - t₁ ∧ ¬ L ∣ (r : (ZMod 3)[X]) - t₂}
      = 3 ^ L.natDegree - (if L ∣ t₁ - t₂ then 1 else 2) := by
  classical
  let a : Polynomial.degreeLT (ZMod 3) L.natDegree :=
    ⟨t₁ %ₘ L, modByMonic_mem_degreeLT hL⟩
  let b : Polynomial.degreeLT (ZMod 3) L.natDegree :=
    ⟨t₂ %ₘ L, modByMonic_mem_degreeLT hL⟩
  have hiff : ∀ r : Polynomial.degreeLT (ZMod 3) L.natDegree,
      (¬ L ∣ (r : (ZMod 3)[X]) - t₁ ∧ ¬ L ∣ (r : (ZMod 3)[X]) - t₂) ↔ r ≠ a ∧ r ≠ b := by
    intro r
    have h1 : L ∣ (r : (ZMod 3)[X]) - t₁ ↔ r = a := by
      constructor
      · intro h
        have h' : L ∣ (r : (ZMod 3)[X]) - (a : (ZMod 3)[X]) := by
          have ha : L ∣ (a : (ZMod 3)[X]) - t₁ := dvd_modByMonic_sub t₁ L
          have heq : (r : (ZMod 3)[X]) - (a : (ZMod 3)[X]) =
              ((r : (ZMod 3)[X]) - t₁) - ((a : (ZMod 3)[X]) - t₁) := by ring
          rw [heq]
          exact dvd_sub h ha
        exact Subtype.ext (eq_of_dvd_sub_of_mem_degreeLT hL r.2 a.2 h')
      · rintro rfl
        exact dvd_modByMonic_sub t₁ L
    have h2 : L ∣ (r : (ZMod 3)[X]) - t₂ ↔ r = b := by
      constructor
      · intro h
        have h' : L ∣ (r : (ZMod 3)[X]) - (b : (ZMod 3)[X]) := by
          have hb : L ∣ (b : (ZMod 3)[X]) - t₂ := dvd_modByMonic_sub t₂ L
          have heq : (r : (ZMod 3)[X]) - (b : (ZMod 3)[X]) =
              ((r : (ZMod 3)[X]) - t₂) - ((b : (ZMod 3)[X]) - t₂) := by ring
          rw [heq]
          exact dvd_sub h hb
        exact Subtype.ext (eq_of_dvd_sub_of_mem_degreeLT hL r.2 b.2 h')
      · rintro rfl
        exact dvd_modByMonic_sub t₂ L
    rw [h1, h2]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), card_degreeLT_ne_two]
  have hab : a = b ↔ L ∣ t₁ - t₂ := by
    constructor
    · intro h
      have h1 : L ∣ (a : (ZMod 3)[X]) - t₁ := dvd_modByMonic_sub t₁ L
      have h2 : L ∣ (b : (ZMod 3)[X]) - t₂ := dvd_modByMonic_sub t₂ L
      have hzero : L ∣ (a : (ZMod 3)[X]) - (b : (ZMod 3)[X]) := by
        rw [h]
        simp
      have heq : t₁ - t₂ =
          -((a : (ZMod 3)[X]) - t₁) + ((a : (ZMod 3)[X]) - (b : (ZMod 3)[X])) +
            ((b : (ZMod 3)[X]) - t₂) := by ring
      rw [heq]
      exact dvd_add (dvd_add (dvd_neg.mpr h1) hzero) h2
    · intro h
      have h1 : L ∣ (a : (ZMod 3)[X]) - t₁ := dvd_modByMonic_sub t₁ L
      have h2 : L ∣ (b : (ZMod 3)[X]) - t₂ := dvd_modByMonic_sub t₂ L
      have hdiff : L ∣ (a : (ZMod 3)[X]) - (b : (ZMod 3)[X]) := by
        have heq : (a : (ZMod 3)[X]) - (b : (ZMod 3)[X]) =
            ((a : (ZMod 3)[X]) - t₁) - ((b : (ZMod 3)[X]) - t₂) + (t₁ - t₂) := by ring
        rw [heq]
        exact dvd_add (dvd_sub h1 h2) h
      exact Subtype.ext (eq_of_dvd_sub_of_mem_degreeLT hL a.2 b.2 hdiff)
  have hfac : (if a = b then 1 else 2) = (if L ∣ t₁ - t₂ then 1 else 2) := by
    by_cases h : L ∣ t₁ - t₂
    · rw [if_pos h, if_pos (hab.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (hab.mp h'))]
  rw [hfac]

/-- 双类乘积筛：`deg A < h` 的样本同时避开 `S` 中每个模的两个坏类。 -/
theorem card_good_two_classes_prod {S : Finset (ZMod 3)[X]}
    (hmono : ∀ L ∈ S, L.Monic) (hirr : ∀ L ∈ S, Irreducible L)
    (t₁ t₂ : (ZMod 3)[X]) {h : ℕ}
    (hsum : (∑ L ∈ S, L.natDegree) ≤ h) :
    Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ∀ L ∈ S, ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - t₁ ∧
          ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - t₂}
      = 3 ^ (h - ∑ L ∈ S, L.natDegree) *
          ∏ L ∈ S, (3 ^ L.natDegree - (if L ∣ t₁ - t₂ then 1 else 2)) := by
  classical
  let ι := {L : (ZMod 3)[X] // L ∈ S}
  let Res : ι → Type := fun L => Polynomial.degreeLT (ZMod 3) L.1.natDegree
  let goodT : (∀ L : ι, Res L) → Prop := fun r =>
    ∀ L : ι, ¬ L.1 ∣ (r L : (ZMod 3)[X]) - t₁ ∧ ¬ L.1 ∣ (r L : (ZMod 3)[X]) - t₂
  let canon : Polynomial.degreeLT (ZMod 3) h → (∀ L : ι, Res L) := fun A L =>
    ⟨(A : (ZMod 3)[X]) ^ 3 %ₘ L.1, modByMonic_mem_degreeLT (hmono L.1 L.2)⟩
  have hgoodiff : ∀ A : Polynomial.degreeLT (ZMod 3) h,
      (∀ L ∈ S, ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - t₁ ∧
          ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - t₂) ↔ goodT (canon A) := by
    intro A
    constructor
    · intro hA L
      have hL := hA L.1 L.2
      constructor
      · rw [dvd_modByMonic_sub_iff]
        exact hL.1
      · rw [dvd_modByMonic_sub_iff]
        exact hL.2
    · intro h L hL
      have hL' := h ⟨L, hL⟩
      constructor
      · rw [← dvd_modByMonic_sub_iff]
        exact hL'.1
      · rw [← dvd_modByMonic_sub_iff]
        exact hL'.2
  have hfiber : ∀ r : (∀ L : ι, Res L),
      Nat.card {A : Polynomial.degreeLT (ZMod 3) h // canon A = r}
        = 3 ^ (h - ∑ L ∈ S, L.natDegree) := by
    intro r
    let c : (ZMod 3)[X] → (ZMod 3)[X] := fun L =>
      if hL : L ∈ S then ((r ⟨L, hL⟩ : Res ⟨L, hL⟩) : (ZMod 3)[X]) else 0
    have hiff : ∀ A : Polynomial.degreeLT (ZMod 3) h,
        canon A = r ↔ ∀ L ∈ S, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L := by
      intro A
      constructor
      · intro h L hL
        have hL' := congrFun h ⟨L, hL⟩
        have hval : ((A : (ZMod 3)[X]) ^ 3 %ₘ L) = ((r ⟨L, hL⟩ : Res ⟨L, hL⟩) : (ZMod 3)[X]) :=
          congrArg Subtype.val hL'
        have hmod : L ∣ (A : (ZMod 3)[X]) ^ 3 %ₘ L - (r ⟨L, hL⟩ : (ZMod 3)[X]) := by
          rw [hval]
          simp
        have h1 : L ∣ (A : (ZMod 3)[X]) ^ 3 %ₘ L - (A : (ZMod 3)[X]) ^ 3 :=
          dvd_modByMonic_sub _ L
        have h2 : L ∣ (A : (ZMod 3)[X]) ^ 3 - (r ⟨L, hL⟩ : (ZMod 3)[X]) := by
          have := dvd_sub hmod h1
          convert this using 1
          ring
        rwa [show c L = ((r ⟨L, hL⟩ : Res ⟨L, hL⟩) : (ZMod 3)[X]) from dif_pos hL]
      · intro h
        funext L
        apply Subtype.ext
        have hcond : L.1 ∣ (A : (ZMod 3)[X]) ^ 3 - c L.1 := h L.1 L.2
        rw [show c L.1 = ((r L : Res L) : (ZMod 3)[X]) from dif_pos L.2] at hcond
        have h1 : L.1 ∣ (A : (ZMod 3)[X]) ^ 3 %ₘ L.1 - (A : (ZMod 3)[X]) ^ 3 :=
          dvd_modByMonic_sub _ L.1
        have h2 : L.1 ∣ (A : (ZMod 3)[X]) ^ 3 %ₘ L.1 - (r L : (ZMod 3)[X]) := by
          have := dvd_add h1 hcond
          convert this using 1
          ring
        exact eq_of_dvd_sub_of_mem_degreeLT (hmono L.1 L.2)
          (modByMonic_mem_degreeLT (hmono L.1 L.2)) (r L).2 h2
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
    exact card_bad_cube_prod hmono hirr c hsum
  have hcard1 : Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ∀ L ∈ S, ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - t₁ ∧
          ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - t₂}
      = (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h => goodT (canon A))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hgoodiff A
  have hfiberwise := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h => goodT (canon A)))
    (f := canon) (t := (Finset.univ : Finset (∀ L : ι, Res L)))
    (fun A _ => Finset.mem_univ _)
  have hterm : ∀ b : (∀ L : ι, Res L),
      (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
        goodT (canon A) ∧ canon A = b)).card
        = if goodT b then 3 ^ (h - ∑ L ∈ S, L.natDegree) else 0 := by
    intro b
    by_cases hb : goodT b
    · rw [if_pos hb]
      have hset : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
            goodT (canon A) ∧ canon A = b))
          = Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h => canon A = b) := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨-, h2⟩
          exact h2
        · intro h2
          exact ⟨by rw [h2]; exact hb, h2⟩
      rw [hset, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hfiber b
    · rw [if_neg hb]
      have hempty : (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
          goodT (canon A) ∧ canon A = b)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro A _
        rintro ⟨h1, h2⟩
        exact hb (h2 ▸ h1)
      rw [hempty]
      simp
  have hsum_eq : Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ∀ L ∈ S, ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - t₁ ∧
          ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - t₂}
      = ∑ b : (∀ L : ι, Res L), if goodT b then 3 ^ (h - ∑ L ∈ S, L.natDegree) else 0 := by
    rw [hcard1, hfiberwise]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [show (Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
          goodT (canon A))).filter (fun A => canon A = b)
        = Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
            goodT (canon A) ∧ canon A = b) from by
      ext A
      simp]
    exact hterm b
  have hsum_const : (∑ b : (∀ L : ι, Res L),
        if goodT b then 3 ^ (h - ∑ L ∈ S, L.natDegree) else 0)
      = Nat.card {b : (∀ L : ι, Res L) // goodT b} *
          3 ^ (h - ∑ L ∈ S, L.natDegree) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hcount : Nat.card {b : (∀ L : ι, Res L) // goodT b}
      = ∏ L : ι, (3 ^ L.1.natDegree - (if L.1 ∣ t₁ - t₂ then 1 else 2)) := by
    have h1 : Nat.card {b : (∀ L : ι, Res L) // goodT b}
        = Nat.card (∀ L : ι, {r : Res L //
            ¬ L.1 ∣ (r : (ZMod 3)[X]) - t₁ ∧ ¬ L.1 ∣ (r : (ZMod 3)[X]) - t₂}) :=
      Nat.card_congr (Equiv.subtypePiEquivPi
        (p := fun L (r : Res L) =>
          ¬ L.1 ∣ (r : (ZMod 3)[X]) - t₁ ∧ ¬ L.1 ∣ (r : (ZMod 3)[X]) - t₂))
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_pi]
    refine Finset.prod_congr rfl (fun L _ => ?_)
    rw [← Nat.card_eq_fintype_card]
    exact card_good_residue (hmono L.1 L.2)
  have hprod : (∏ L : ι, (3 ^ L.1.natDegree - (if L.1 ∣ t₁ - t₂ then 1 else 2)))
      = ∏ L ∈ S, (3 ^ L.natDegree - (if L ∣ t₁ - t₂ then 1 else 2)) := by
    have hattach : S.attach = (Finset.univ : Finset ι) := by
      ext L
      simp
    rw [← hattach, ← Finset.prod_attach S
      (fun L => 3 ^ L.natDegree - (if L ∣ t₁ - t₂ then 1 else 2))]
  rw [hsum_eq, hsum_const, hcount, hprod]
  exact Nat.mul_comm _ _

/-- 三元组空间的双类乘积筛：`F = H³` 的两半同时避开 `S`。 -/
theorem card_good_cubeTriple_eq {H : (ZMod 3)[X]} {h : ℕ} (hh : 1 ≤ h)
    {S : Finset (ZMod 3)[X]} (hmono : ∀ L ∈ S, L.Monic) (hirr : ∀ L ∈ S, Irreducible L)
    (hsum : (∑ L ∈ S, L.natDegree) ≤ h) :
    Nat.card {p : CubeTriple h // ∀ L ∈ S,
        ¬ L ∣ cubeTriplePoly p ∧ ¬ L ∣ H ^ 3 - cubeTriplePoly p}
      = 3 ^ (3 * h - 1 - ∑ L ∈ S, L.natDegree) *
          ∏ L ∈ S, (3 ^ L.natDegree - (if L ∣ H ^ 3 then 1 else 2)) := by
  classical
  let β := Polynomial.degreeLT (ZMod 3) h
  let γ := {C : (ZMod 3)[X] // C.Monic ∧ C.natDegree = h - 1}
  let t₁ : β × γ → (ZMod 3)[X] := fun q =>
    -(X * (q.1 : (ZMod 3)[X]) ^ 3 + X ^ 2 * (q.2.1 : (ZMod 3)[X]) ^ 3)
  let t₂ : β × γ → (ZMod 3)[X] := fun q =>
    H ^ 3 - X * (q.1 : (ZMod 3)[X]) ^ 3 - X ^ 2 * (q.2.1 : (ZMod 3)[X]) ^ 3
  let goodA : β × γ → Polynomial.degreeLT (ZMod 3) h → Prop := fun q A =>
    ∀ L ∈ S, ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - t₁ q ∧ ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - t₂ q
  have hfiber : ∀ q : β × γ,
      Nat.card {A : Polynomial.degreeLT (ZMod 3) h // goodA q A}
        = 3 ^ (h - ∑ L ∈ S, L.natDegree) *
            ∏ L ∈ S, (3 ^ L.natDegree - (if L ∣ H ^ 3 then 1 else 2)) := by
    intro q
    have h := card_good_two_classes_prod hmono hirr (t₁ q) (t₂ q) hsum
    have ht : t₁ q - t₂ q = -H ^ 3 := by
      simp only [t₁, t₂]
      ring
    have hfac : ∀ L : (ZMod 3)[X], (if L ∣ -H ^ 3 then 1 else 2) = (if L ∣ H ^ 3 then 1 else 2) := by
      intro L
      by_cases hL : L ∣ H ^ 3
      · rw [if_pos hL, if_pos (dvd_neg.mpr hL)]
      · rw [if_neg hL, if_neg (fun h' => hL (dvd_neg.mp h'))]
    rw [ht] at h
    rw [show (∏ L ∈ S, (3 ^ L.natDegree - (if L ∣ -H ^ 3 then 1 else 2)))
          = ∏ L ∈ S, (3 ^ L.natDegree - (if L ∣ H ^ 3 then 1 else 2)) from by
        refine Finset.prod_congr rfl (fun L _ => ?_)
        rw [hfac L]] at h
    exact h
  let e : {p : CubeTriple h // ∀ L ∈ S,
      ¬ L ∣ cubeTriplePoly p ∧ ¬ L ∣ H ^ 3 - cubeTriplePoly p} ≃
      Sigma (fun q : β × γ => {A : Polynomial.degreeLT (ZMod 3) h // goodA q A}) :=
    { toFun := fun p =>
        ⟨p.1.2, ⟨p.1.1, by
          intro L hL
          have hp := p.2 L hL
          have hP : (p.1.1 : (ZMod 3)[X]) ^ 3 - t₁ p.1.2 = cubeTriplePoly p.1 := by
            simp only [t₁, cubeTriplePoly]
            ring
          have hQ : (p.1.1 : (ZMod 3)[X]) ^ 3 - t₂ p.1.2 =
              -(H ^ 3 - cubeTriplePoly p.1) := by
            simp only [t₂, cubeTriplePoly]
            ring
          refine ⟨?_, ?_⟩
          · rw [hP]
            exact hp.1
          · rw [hQ, dvd_neg]
            exact hp.2⟩⟩
      invFun := fun s =>
        ⟨(s.2.1, s.1), by
          intro L hL
          have hs := s.2.2 L hL
          have hP : (s.2.1 : (ZMod 3)[X]) ^ 3 - t₁ s.1 = cubeTriplePoly (s.2.1, s.1) := by
            simp only [t₁, cubeTriplePoly]
            ring
          have hQ : (s.2.1 : (ZMod 3)[X]) ^ 3 - t₂ s.1 =
              -(H ^ 3 - cubeTriplePoly (s.2.1, s.1)) := by
            simp only [t₂, cubeTriplePoly]
            ring
          refine ⟨?_, ?_⟩
          · rw [← hP]
            exact hs.1
          · have hQ' : H ^ 3 - cubeTriplePoly (s.2.1, s.1) =
                -((s.2.1 : (ZMod 3)[X]) ^ 3 - t₂ s.1) := by
              rw [hQ]
              ring
            rw [hQ', dvd_neg]
            exact hs.2⟩
      left_inv := fun p => Subtype.ext rfl
      right_inv := fun s => rfl }
  have hcard : Nat.card {p : CubeTriple h // ∀ L ∈ S,
        ¬ L ∣ cubeTriplePoly p ∧ ¬ L ∣ H ^ 3 - cubeTriplePoly p}
      = ∑ q : β × γ, Nat.card {A : Polynomial.degreeLT (ZMod 3) h // goodA q A} := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [← Nat.card_eq_fintype_card]
  have hq : Nat.card (β × γ) = 3 ^ h * 3 ^ (h - 1) := by
    rw [Nat.card_prod, card_degreeLT_nat, card_monicDeg_nat]
  calc Nat.card {p : CubeTriple h // ∀ L ∈ S,
        ¬ L ∣ cubeTriplePoly p ∧ ¬ L ∣ H ^ 3 - cubeTriplePoly p}
      = ∑ q : β × γ, Nat.card {A : Polynomial.degreeLT (ZMod 3) h // goodA q A} := hcard
    _ = ∑ _q : β × γ, (3 ^ (h - ∑ L ∈ S, L.natDegree) *
          ∏ L ∈ S, (3 ^ L.natDegree - (if L ∣ H ^ 3 then 1 else 2))) := by
        refine Finset.sum_congr rfl (fun q _ => hfiber q)
    _ = Nat.card (β × γ) * (3 ^ (h - ∑ L ∈ S, L.natDegree) *
          ∏ L ∈ S, (3 ^ L.natDegree - (if L ∣ H ^ 3 then 1 else 2))) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]
    _ = (3 ^ h * 3 ^ (h - 1)) * (3 ^ (h - ∑ L ∈ S, L.natDegree) *
          ∏ L ∈ S, (3 ^ L.natDegree - (if L ∣ H ^ 3 then 1 else 2))) := by
        rw [hq]
    _ = 3 ^ (3 * h - 1 - ∑ L ∈ S, L.natDegree) *
          ∏ L ∈ S, (3 ^ L.natDegree - (if L ∣ H ^ 3 then 1 else 2)) := by
        rw [show (3 ^ h * 3 ^ (h - 1)) * (3 ^ (h - ∑ L ∈ S, L.natDegree) *
              ∏ L ∈ S, (3 ^ L.natDegree - (if L ∣ H ^ 3 then 1 else 2)))
            = (3 ^ h * 3 ^ (h - 1) * 3 ^ (h - ∑ L ∈ S, L.natDegree)) *
              ∏ L ∈ S, (3 ^ L.natDegree - (if L ∣ H ^ 3 then 1 else 2)) from by ring]
        rw [← pow_add, ← pow_add]
        congr 1
        congr 1
        omega

-- 公理审计
#print axioms modByMonic_mem_degreeLT
#print axioms eq_of_dvd_sub_of_mem_degreeLT
#print axioms dvd_modByMonic_sub_iff
#print axioms card_degreeLT_ne_two
#print axioms card_good_residue
#print axioms card_good_two_classes_prod
#print axioms card_good_cubeTriple_eq

end FormalDerivativeParity
