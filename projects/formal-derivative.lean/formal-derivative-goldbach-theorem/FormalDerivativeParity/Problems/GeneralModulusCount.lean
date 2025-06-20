import FormalDerivativeParity.Problems.DivisibilityCounts
import FormalDerivativeParity.Problems.CubeSieveProduct
import FormalDerivativeParity.Problems.TripleSieveTwoClasses

/-!
# 一般目标的平方自由模数计数

蓝图 §7.2 的纸面起点：设 `F` 首一、`deg F = n`，`P` 遍历所有 `n-1` 次首一多项式。
对两两不同的首一不可约模 `S`（`∑_{L∈S} deg L ≤ n-1`），本模块证明

* `card_bad_general`：`∏_{L∈S} L ∣ P (F - P)` 的 `P` 个数恰为
  `3 ^ ((n-1) - ∑ deg L) * ∏_{L∈S} (if L ∣ F then 1 else 2)`；
* 单模数局部因子 `card_bad_residue`：模 `L` 的坏剩余类数为 `1`（`L ∣ F`）或 `2`；
* 纤维计数 `card_fiber_general`：固定平方自由模数系统的解数为 `3 ^ ((n-1) - ∑ deg L)`。

与立方模型的三元组计数不同，这里直接对一般 `F` 使用模 `∏ L` 的均匀分布；
CRT 只用于把逐模数的解拼成一个平方自由模数系统，不需要把一切素因子一次取乘积。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators Classical

/-- 次数小于 `deg L` 的多项式被首一 `L` 整除时必为零。 -/
theorem dvd_iff_eq_zero_of_mem_degreeLT {L r : (ZMod 3)[X]} (hL : L.Monic)
    (hr : r ∈ Polynomial.degreeLT (ZMod 3) L.natDegree) :
    L ∣ r ↔ r = 0 := by
  constructor
  · intro h
    have hdeg : r.degree < L.degree := by
      rw [degree_eq_natDegree hL.ne_zero]
      exact mem_degreeLT.mp hr
    exact eq_zero_of_dvd_of_degree_lt h hdeg
  · rintro rfl
    simp

/-- 对 `deg r < deg L` 的剩余 `r`，`L ∣ r - t` 当且仅当 `r = t %ₘ L`。 -/
theorem dvd_sub_iff_eq_modByMonic {L r t : (ZMod 3)[X]} (hL : L.Monic)
    (hr : r ∈ Polynomial.degreeLT (ZMod 3) L.natDegree) :
    L ∣ r - t ↔ r = t %ₘ L := by
  constructor
  · intro h
    have h1 : L ∣ r - t %ₘ L := by
      have h2 : L ∣ t %ₘ L - t := dvd_modByMonic_sub t L
      have heq : r - t %ₘ L = (r - t) - (t %ₘ L - t) := by ring
      rw [heq]
      exact dvd_sub h h2
    have hr' : r ∈ Polynomial.degreeLT (ZMod 3) L.natDegree := hr
    have ht' : t %ₘ L ∈ Polynomial.degreeLT (ZMod 3) L.natDegree :=
      modByMonic_mem_degreeLT hL
    exact eq_of_dvd_sub_of_mem_degreeLT hL hr' ht' (by simpa using h1)
  · rintro rfl
    exact dvd_modByMonic_sub t L

/-- 有限个两两互素的首一多项式上的线性 CRT：同余组 `r ≡ c L (mod L)` 总有解。 -/
theorem exists_dvd_sub_finset {S : Finset (ZMod 3)[X]}
    (hcop : (S : Set (ZMod 3)[X]).Pairwise (fun L L' => IsCoprime L L'))
    (c : (ZMod 3)[X] → (ZMod 3)[X]) :
    ∃ r : (ZMod 3)[X], ∀ L ∈ S, L ∣ r - c L := by
  classical
  induction S using Finset.induction with
  | empty =>
      exact ⟨0, by simp⟩
  | insert a T ha ih =>
      have hcopT : (T : Set (ZMod 3)[X]).Pairwise (fun L L' => IsCoprime L L') := by
        intro L hL L' hL' hne
        exact hcop (Finset.mem_insert_of_mem hL) (Finset.mem_insert_of_mem hL') hne
      obtain ⟨r, hr⟩ := ih hcopT
      set D : (ZMod 3)[X] := ∏ L ∈ T, L with hD
      have hcopD : IsCoprime a D := by
        rw [hD]
        refine IsCoprime.prod_right (fun L hL => ?_)
        exact (hcop (Finset.mem_insert_self a T) (Finset.mem_insert_of_mem hL)
          (by intro h; exact ha (h.symm ▸ hL)))
      obtain ⟨t, hta, htD⟩ :=
        crt_particular_solution (P := a) (Q := D) (A := r - c a) hcopD
      refine ⟨c a + t, ?_⟩
      intro L hL
      rcases Finset.mem_insert.mp hL with rfl | hL
      · simpa using hta
      · have hLD : L ∣ D := by
          rw [hD]
          exact Finset.dvd_prod_of_mem (fun L => L) hL
        have h1 : L ∣ (r - c a) - t := hLD.trans htD
        have heq : c a + t - c L = (r - c L) - ((r - c a) - t) := by ring
        rw [heq]
        exact dvd_sub (hr L hL) h1

/-- 平方自由模数系统的纤维计数：固定 `r ≡ c L (mod L)` 的解数为
`3 ^ ((n-1) - ∑ deg L)`。 -/
theorem card_fiber_general {S : Finset (ZMod 3)[X]}
    (hmono : ∀ L ∈ S, L.Monic) (hirr : ∀ L ∈ S, Irreducible L)
    (c : (ZMod 3)[X] → (ZMod 3)[X]) {n : ℕ}
    (hsum : (∑ L ∈ S, L.natDegree) ≤ n - 1) :
    Nat.card {P : MonicDeg (F := ZMod 3) (n - 1) // ∀ L ∈ S, L ∣ P.1 - c L}
      = 3 ^ ((n - 1) - ∑ L ∈ S, L.natDegree) := by
  classical
  have hcop : (S : Set (ZMod 3)[X]).Pairwise (fun L L' => IsCoprime L L') :=
    pairwise_coprime_of_monic_irreducible hmono hirr
  obtain ⟨r, hr⟩ := exists_dvd_sub_finset hcop c
  set D : (ZMod 3)[X] := ∏ L ∈ S, L with hD
  have hDmono : D.Monic := by
    rw [hD]
    exact monic_prod_of_monic S (fun L => L) hmono
  have hDdeg : D.natDegree = ∑ L ∈ S, L.natDegree := by
    rw [hD, natDegree_prod]
    intro L hL
    exact (hmono L hL).ne_zero
  have hDne : D ≠ 0 := hDmono.ne_zero
  set r' : (ZMod 3)[X] := r %ₘ D with hr'
  have hr'deg : r'.degree < ((D.natDegree : ℕ) : WithBot ℕ) := by
    have h := Polynomial.degree_modByMonic_lt r hDmono
    rwa [degree_eq_natDegree hDne] at h
  have hr'c : ∀ L ∈ S, L ∣ r' - c L := by
    intro L hL
    have hLD : L ∣ D := by
      rw [hD]
      exact Finset.dvd_prod_of_mem (fun L => L) hL
    have hdiv : D ∣ r - r' := by
      have hmod : r %ₘ D = r' := rfl
      have h' := r.modByMonic_add_div D
      rw [hmod] at h'
      refine ⟨r /ₘ D, ?_⟩
      rw [sub_eq_iff_eq_add]
      simpa [add_comm] using h'.symm
    have h1 : L ∣ r - r' := hLD.trans hdiv
    have heq : r' - c L = (r - c L) - (r - r') := by ring
    rw [heq]
    exact dvd_sub (hr L hL) h1
  have hiff : ∀ P : MonicDeg (F := ZMod 3) (n - 1),
      (∀ L ∈ S, L ∣ P.1 - c L) ↔ D ∣ P.1 - r' := by
    intro P
    constructor
    · intro hP
      refine Finset.prod_dvd_of_coprime hcop (fun L hL => ?_)
      have heq : P.1 - r' = (P.1 - c L) - (r' - c L) := by ring
      rw [heq]
      exact dvd_sub (hP L hL) (hr'c L hL)
    · intro hP L hL
      have hLD : L ∣ D := by
        rw [hD]
        exact Finset.dvd_prod_of_mem (fun L => L) hL
      have h1 : L ∣ P.1 - r' := hLD.trans hP
      have heq : P.1 - c L = (P.1 - r') + (r' - c L) := by ring
      rw [heq]
      exact dvd_add h1 (hr'c L hL)
  have hcard := card_dvd_sub (F := ZMod 3) (n := n - 1) D r' hDmono rfl hr'deg
    (by rw [hDdeg]; exact hsum)
  rw [hDdeg, ZMod.card] at hcard
  calc Nat.card {P : MonicDeg (F := ZMod 3) (n - 1) // ∀ L ∈ S, L ∣ P.1 - c L}
      = Nat.card {P : MonicDeg (F := ZMod 3) (n - 1) // D ∣ P.1 - r'} :=
        Nat.card_congr (Equiv.subtypeEquivRight hiff)
    _ = 3 ^ ((n - 1) - ∑ L ∈ S, L.natDegree) := hcard

/-- 单模数的两个坏剩余：`{0, F %ₘ L}` 的基数，`L ∣ F` 时重合。 -/
theorem card_two_residues {L : (ZMod 3)[X]} (hL : L.Monic) (F : (ZMod 3)[X]) :
    Nat.card {r : Polynomial.degreeLT (ZMod 3) L.natDegree //
        (r : (ZMod 3)[X]) = 0 ∨ (r : (ZMod 3)[X]) = F %ₘ L}
      = if L ∣ F then 1 else 2 := by
  classical
  let a : Polynomial.degreeLT (ZMod 3) L.natDegree :=
    ⟨F %ₘ L, modByMonic_mem_degreeLT hL⟩
  have hiff : ∀ r : Polynomial.degreeLT (ZMod 3) L.natDegree,
      ((r : (ZMod 3)[X]) = 0 ∨ (r : (ZMod 3)[X]) = F %ₘ L) ↔ (r = 0 ∨ r = a) := by
    intro r
    constructor
    · rintro (h | h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rintro (h | h)
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  have hcard : Nat.card {r : Polynomial.degreeLT (ZMod 3) L.natDegree // r = 0 ∨ r = a}
      = if a = 0 then 1 else 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    by_cases ha : a = 0
    · rw [if_pos ha]
      have hsingle : (Finset.univ.filter (fun r : Polynomial.degreeLT (ZMod 3) L.natDegree =>
          r = 0 ∨ r = a)) = {0} := by
        ext r
        simp [ha]
      rw [hsingle, Finset.card_singleton]
    · rw [if_neg ha]
      have hpair : (Finset.univ.filter (fun r : Polynomial.degreeLT (ZMod 3) L.natDegree =>
          r = 0 ∨ r = a)) = {0, a} := by
        ext r
        simp [ha, eq_comm]
      rw [hpair, Finset.card_pair (Ne.symm ha)]
  rw [hcard]
  have hFa : a = 0 ↔ L ∣ F := by
    constructor
    · intro h
      exact (modByMonic_eq_zero_iff_dvd hL).mp (Subtype.ext_iff.mp h)
    · intro h
      exact Subtype.ext ((modByMonic_eq_zero_iff_dvd hL).mpr h)
  by_cases hF : L ∣ F
  · rw [if_pos (hFa.mpr hF), if_pos hF]
  · rw [if_neg (fun h => hF (hFa.mp h)), if_neg hF]

/-- **一般目标的平方自由模数计数**：`∏_{L∈S} L ∣ P (F - P)` 的 `P` 个数。 -/
theorem card_bad_general {F : (ZMod 3)[X]} (_hF : F.Monic) {n : ℕ} (_hFn : F.natDegree = n)
    {S : Finset (ZMod 3)[X]} (hmono : ∀ L ∈ S, L.Monic) (hirr : ∀ L ∈ S, Irreducible L)
    (hsum : (∑ L ∈ S, L.natDegree) ≤ n - 1) :
    Nat.card {P : MonicDeg (F := ZMod 3) (n - 1) // ∀ L ∈ S, L ∣ P.1 * (F - P.1)}
      = 3 ^ ((n - 1) - ∑ L ∈ S, L.natDegree) * ∏ L ∈ S, (if L ∣ F then 1 else 2) := by
  classical
  let ι := {L : (ZMod 3)[X] // L ∈ S}
  let Res : ι → Type := fun L => Polynomial.degreeLT (ZMod 3) L.1.natDegree
  let badT : (∀ L : ι, Res L) → Prop := fun r =>
    ∀ L : ι, (r L : (ZMod 3)[X]) = 0 ∨ (r L : (ZMod 3)[X]) = F %ₘ L.1
  let canon : MonicDeg (F := ZMod 3) (n - 1) → (∀ L : ι, Res L) := fun P L =>
    ⟨P.1 %ₘ L.1, modByMonic_mem_degreeLT (hmono L.1 L.2)⟩
  have hbadiff : ∀ P : MonicDeg (F := ZMod 3) (n - 1),
      (∀ L ∈ S, L ∣ P.1 * (F - P.1)) ↔ badT (canon P) := by
    intro P
    constructor
    · intro hP L
      have hL := hP L.1 L.2
      have hprime : Prime L.1 := (hirr L.1 L.2).prime
      rw [hprime.dvd_mul] at hL
      rcases hL with h | h
      · left
        have h1 : L.1 ∣ P.1 %ₘ L.1 - P.1 := dvd_modByMonic_sub P.1 L.1
        have h0 : L.1 ∣ P.1 %ₘ L.1 - 0 := by
          have heq : P.1 %ₘ L.1 - 0 = (P.1 %ₘ L.1 - P.1) + (P.1 - 0) := by ring
          rw [heq]
          exact dvd_add h1 (by simpa using h)
        have := (dvd_sub_iff_eq_modByMonic (hmono L.1 L.2)
          (modByMonic_mem_degreeLT (hmono L.1 L.2))).mp h0
        have this' : P.1 %ₘ L.1 = 0 := by simpa using this
        exact this'
      · right
        have h' : L.1 ∣ P.1 - F := by
          have heq : P.1 - F = -(F - P.1) := by ring
          rw [heq]
          exact dvd_neg.mpr h
        have h1 : L.1 ∣ P.1 %ₘ L.1 - P.1 := dvd_modByMonic_sub P.1 L.1
        have h0 : L.1 ∣ P.1 %ₘ L.1 - F := by
          have heq : P.1 %ₘ L.1 - F = (P.1 %ₘ L.1 - P.1) + (P.1 - F) := by ring
          rw [heq]
          exact dvd_add h1 h'
        exact (dvd_sub_iff_eq_modByMonic (hmono L.1 L.2)
          (modByMonic_mem_degreeLT (hmono L.1 L.2))).mp h0
    · intro hbad L hL
      have hLbad := hbad ⟨L, hL⟩
      have hprime : Prime L := (hirr L hL).prime
      rw [hprime.dvd_mul]
      rcases hLbad with h0 | hFmod
      · left
        have hzero : P.1 %ₘ L = 0 := h0
        have h1 : L ∣ P.1 %ₘ L - P.1 := dvd_modByMonic_sub P.1 L
        rw [hzero] at h1
        have hP : L ∣ P.1 := by
          have hneg : L ∣ -P.1 := by simpa using h1
          exact dvd_neg.mp hneg
        exact hP
      · right
        have hmod : P.1 %ₘ L = F %ₘ L := hFmod
        have h1 : L ∣ P.1 %ₘ L - P.1 := dvd_modByMonic_sub P.1 L
        have h2 : L ∣ P.1 %ₘ L - F := by
          rw [hmod]
          exact dvd_modByMonic_sub F L
        have hPF : L ∣ P.1 - F := by
          have heq : P.1 - F = (P.1 %ₘ L - F) - (P.1 %ₘ L - P.1) := by ring
          rw [heq]
          exact dvd_sub h2 h1
        have hFP : L ∣ F - P.1 := by
          have heq : F - P.1 = -(P.1 - F) := by ring
          rw [heq]
          exact dvd_neg.mpr hPF
        exact hFP
  have hfiber : ∀ r : (∀ L : ι, Res L),
      Nat.card {P : MonicDeg (F := ZMod 3) (n - 1) // canon P = r}
        = 3 ^ ((n - 1) - ∑ L ∈ S, L.natDegree) := by
    intro r
    let c : (ZMod 3)[X] → (ZMod 3)[X] := fun L =>
      if hL : L ∈ S then ((r ⟨L, hL⟩ : Res ⟨L, hL⟩) : (ZMod 3)[X]) else 0
    have hiff : ∀ P : MonicDeg (F := ZMod 3) (n - 1),
        canon P = r ↔ ∀ L ∈ S, L ∣ P.1 - c L := by
      intro P
      constructor
      · intro h L hL
        have hL' := congrFun h ⟨L, hL⟩
        have hval : P.1 %ₘ L = ((r ⟨L, hL⟩ : Res ⟨L, hL⟩) : (ZMod 3)[X]) :=
          congrArg Subtype.val hL'
        rw [show c L = ((r ⟨L, hL⟩ : Res ⟨L, hL⟩) : (ZMod 3)[X]) from dif_pos hL]
        rw [← hval]
        have h := dvd_modByMonic_sub P.1 L
        have h' : L ∣ P.1 - P.1 %ₘ L := by
          rw [show P.1 - P.1 %ₘ L = -(P.1 %ₘ L - P.1) from by ring]
          exact dvd_neg.mpr h
        exact h'
      · intro h
        funext L
        apply Subtype.ext
        have hcond : L.1 ∣ P.1 - c L.1 := h L.1 L.2
        rw [show c L.1 = ((r L : Res L) : (ZMod 3)[X]) from dif_pos L.2] at hcond
        have h1 : L.1 ∣ P.1 %ₘ L.1 - P.1 := dvd_modByMonic_sub P.1 L.1
        have h2 : L.1 ∣ P.1 %ₘ L.1 - (r L : (ZMod 3)[X]) := by
          have heq : P.1 %ₘ L.1 - (r L : (ZMod 3)[X]) =
              (P.1 %ₘ L.1 - P.1) + (P.1 - (r L : (ZMod 3)[X])) := by ring
          rw [heq]
          exact dvd_add h1 hcond
        exact eq_of_dvd_sub_of_mem_degreeLT (hmono L.1 L.2)
          (modByMonic_mem_degreeLT (hmono L.1 L.2)) (r L).2 h2
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
    exact card_fiber_general hmono hirr c hsum
  have hcard1 : Nat.card {P : MonicDeg (F := ZMod 3) (n - 1) //
        ∀ L ∈ S, L ∣ P.1 * (F - P.1)}
      = (Finset.univ.filter (fun P : MonicDeg (F := ZMod 3) (n - 1) =>
          badT (canon P))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hbadiff P
  have hfiberwise := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun P : MonicDeg (F := ZMod 3) (n - 1) => badT (canon P)))
    (f := canon) (t := (Finset.univ : Finset (∀ L : ι, Res L)))
    (fun P _ => Finset.mem_univ _)
  have hterm : ∀ b : (∀ L : ι, Res L),
      (Finset.univ.filter (fun P : MonicDeg (F := ZMod 3) (n - 1) =>
        badT (canon P) ∧ canon P = b)).card
        = if badT b then 3 ^ ((n - 1) - ∑ L ∈ S, L.natDegree) else 0 := by
    intro b
    by_cases hb : badT b
    · rw [if_pos hb]
      have hset : (Finset.univ.filter (fun P : MonicDeg (F := ZMod 3) (n - 1) =>
            badT (canon P) ∧ canon P = b))
          = Finset.univ.filter (fun P : MonicDeg (F := ZMod 3) (n - 1) => canon P = b) := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨-, h2⟩
          exact h2
        · intro h2
          exact ⟨by rw [h2]; exact hb, h2⟩
      rw [hset, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hfiber b
    · rw [if_neg hb]
      have hempty : (Finset.univ.filter (fun P : MonicDeg (F := ZMod 3) (n - 1) =>
          badT (canon P) ∧ canon P = b)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro P _
        rintro ⟨h1, h2⟩
        exact hb (h2 ▸ h1)
      rw [hempty]
      simp
  have hsum_eq : Nat.card {P : MonicDeg (F := ZMod 3) (n - 1) //
        ∀ L ∈ S, L ∣ P.1 * (F - P.1)}
      = ∑ b : (∀ L : ι, Res L),
          if badT b then 3 ^ ((n - 1) - ∑ L ∈ S, L.natDegree) else 0 := by
    rw [hcard1, hfiberwise]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [show (Finset.univ.filter (fun P : MonicDeg (F := ZMod 3) (n - 1) =>
          badT (canon P))).filter (fun P => canon P = b)
        = Finset.univ.filter (fun P : MonicDeg (F := ZMod 3) (n - 1) =>
            badT (canon P) ∧ canon P = b) from by
      ext P
      simp]
    exact hterm b
  have hsum_const : (∑ b : (∀ L : ι, Res L),
        if badT b then 3 ^ ((n - 1) - ∑ L ∈ S, L.natDegree) else 0)
      = Nat.card {b : (∀ L : ι, Res L) // badT b} *
          3 ^ ((n - 1) - ∑ L ∈ S, L.natDegree) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hcount : Nat.card {b : (∀ L : ι, Res L) // badT b}
      = ∏ L : ι, (if L.1 ∣ F then 1 else 2) := by
    have h1 : Nat.card {b : (∀ L : ι, Res L) // badT b}
        = Nat.card (∀ L : ι, {r : Res L //
            (r : (ZMod 3)[X]) = 0 ∨ (r : (ZMod 3)[X]) = F %ₘ L.1}) :=
      Nat.card_congr (Equiv.subtypePiEquivPi (p := fun L (r : Res L) =>
        (r : (ZMod 3)[X]) = 0 ∨ (r : (ZMod 3)[X]) = F %ₘ L.1))
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_pi]
    refine Finset.prod_congr rfl (fun L _ => ?_)
    rw [← Nat.card_eq_fintype_card]
    exact card_two_residues (hmono L.1 L.2) F
  have hprod : (∏ L : ι, (if L.1 ∣ F then 1 else 2))
      = ∏ L ∈ S, (if L ∣ F then 1 else 2) := by
    have hattach : S.attach = (Finset.univ : Finset ι) := by
      ext L
      simp
    rw [← hattach, ← Finset.prod_attach S (fun L => if L ∣ F then 1 else 2)]
  rw [hsum_eq, hsum_const, hcount, hprod]
  exact Nat.mul_comm _ _

-- 公理审计
#print axioms dvd_iff_eq_zero_of_mem_degreeLT
#print axioms dvd_sub_iff_eq_modByMonic
#print axioms exists_dvd_sub_finset
#print axioms card_fiber_general
#print axioms card_two_residues
#print axioms card_bad_general

end FormalDerivativeParity
