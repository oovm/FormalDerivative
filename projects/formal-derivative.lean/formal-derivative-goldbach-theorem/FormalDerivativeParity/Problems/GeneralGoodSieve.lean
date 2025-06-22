import FormalDerivativeParity.Problems.GeneralModulusCount
import FormalDerivativeParity.Problems.TripleSieveSmallBound

/-!
# 一般目标的小因子截断筛

`GeneralModulusCount` 给出一般 `F` 的平方自由模数坏类计数。本模块把它转成
“两端都避开小因子”的精确计数与显式下界：

* `card_good_general`：对 `S = smallIrred z`（次数 `≤ z` 的全部首一不可约模），
  两半同时避开 `S` 的 `n-1` 次首一 `P` 个数恰为
  `3 ^ ((n-1) - ∑ deg L) * ∏_{L∈S} (3 ^ deg L - (if L ∣ F then 1 else 2))`；
* `card_good_general_lower`：当 `∑_{L∈S} deg L ≤ n-1` 时，该数至少为
  `3 ^ (n-1) / (10^6 * (z+1)^2)`。

这与立方模型的 `card_good_smallIrred_lower` 平行，但不再依赖 `F = H^3`；
筛法预算仍是总模数次数不超过样本次数，故 `z` 只能取到约 `log_3 n`。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators Classical

/-- 一般目标的“无小因子”精确计数。 -/
theorem card_good_general {F : (ZMod 3)[X]} (_hF : F.Monic) {n : ℕ} (_hFn : F.natDegree = n)
    {z : ℕ} (hsum : (∑ L ∈ smallIrred z, L.natDegree) ≤ n - 1) :
    Nat.card {P : MonicDeg (F := ZMod 3) (n - 1) //
        ∀ L ∈ smallIrred z, ¬ L ∣ P.1 ∧ ¬ L ∣ F - P.1}
      = 3 ^ ((n - 1) - ∑ L ∈ smallIrred z, L.natDegree) *
          ∏ L ∈ smallIrred z, (3 ^ L.natDegree - (if L ∣ F then 1 else 2)) := by
  classical
  let S : Finset (ZMod 3)[X] := smallIrred z
  let ι := {L : (ZMod 3)[X] // L ∈ S}
  let Res : ι → Type := fun L => Polynomial.degreeLT (ZMod 3) L.1.natDegree
  let goodT : (∀ L : ι, Res L) → Prop := fun r =>
    ∀ L : ι, (r L : (ZMod 3)[X]) ≠ 0 ∧ (r L : (ZMod 3)[X]) ≠ F %ₘ L.1
  let canon : MonicDeg (F := ZMod 3) (n - 1) → (∀ L : ι, Res L) := fun P L =>
    ⟨P.1 %ₘ L.1, modByMonic_mem_degreeLT (mem_smallIrred.mp L.2).1⟩
  have hgoodiff : ∀ P : MonicDeg (F := ZMod 3) (n - 1),
      (∀ L ∈ S, ¬ L ∣ P.1 ∧ ¬ L ∣ F - P.1) ↔ goodT (canon P) := by
    intro P
    constructor
    · intro hP L
      have hL := hP L.1 L.2
      constructor
      · intro h0
        have h0' : P.1 %ₘ L.1 = 0 := h0
        apply hL.1
        have h1 : L.1 ∣ P.1 %ₘ L.1 - P.1 := dvd_modByMonic_sub P.1 L.1
        rw [h0'] at h1
        have hneg : L.1 ∣ -P.1 := by simpa using h1
        exact dvd_neg.mp hneg
      · intro hFm
        have hFm' : P.1 %ₘ L.1 = F %ₘ L.1 := hFm
        apply hL.2
        have h1 : L.1 ∣ P.1 %ₘ L.1 - P.1 := dvd_modByMonic_sub P.1 L.1
        have h2 : L.1 ∣ P.1 %ₘ L.1 - F := by
          rw [hFm']
          exact dvd_modByMonic_sub F L.1
        have hPF : L.1 ∣ P.1 - F := by
          have heq : P.1 - F = (P.1 %ₘ L.1 - F) - (P.1 %ₘ L.1 - P.1) := by ring
          rw [heq]
          exact dvd_sub h2 h1
        have heq : F - P.1 = -(P.1 - F) := by ring
        rw [heq]
        exact dvd_neg.mpr hPF
    · intro hgood L hL
      have hLg := hgood ⟨L, hL⟩
      constructor
      · intro hP
        apply hLg.1
        have h0 : L ∣ P.1 %ₘ L - 0 := by
          have h1 : L ∣ P.1 %ₘ L - P.1 := dvd_modByMonic_sub P.1 L
          have heq : P.1 %ₘ L - 0 = (P.1 %ₘ L - P.1) + (P.1 - 0) := by ring
          rw [heq]
          exact dvd_add h1 (by simpa using hP)
        have := (dvd_sub_iff_eq_modByMonic (mem_smallIrred.mp hL).1
          (modByMonic_mem_degreeLT (mem_smallIrred.mp hL).1)).mp h0
        show P.1 %ₘ L = 0
        simpa using this
      · intro hFP
        apply hLg.2
        have h' : L ∣ P.1 - F := by
          have heq : P.1 - F = -(F - P.1) := by ring
          rw [heq]
          exact dvd_neg.mpr hFP
        have h1 : L ∣ P.1 %ₘ L - P.1 := dvd_modByMonic_sub P.1 L
        have h0 : L ∣ P.1 %ₘ L - F := by
          have heq : P.1 %ₘ L - F = (P.1 %ₘ L - P.1) + (P.1 - F) := by ring
          rw [heq]
          exact dvd_add h1 h'
        exact (dvd_sub_iff_eq_modByMonic (mem_smallIrred.mp hL).1
          (modByMonic_mem_degreeLT (mem_smallIrred.mp hL).1)).mp h0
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
        exact eq_of_dvd_sub_of_mem_degreeLT (mem_smallIrred.mp L.2).1
          (modByMonic_mem_degreeLT (mem_smallIrred.mp L.2).1) (r L).2 h2
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
    exact card_fiber_general (fun L hL => (mem_smallIrred.mp hL).1)
      (fun L hL => (mem_smallIrred.mp hL).2.1) c hsum
  have hcard1 : Nat.card {P : MonicDeg (F := ZMod 3) (n - 1) //
        ∀ L ∈ S, ¬ L ∣ P.1 ∧ ¬ L ∣ F - P.1}
      = (Finset.univ.filter (fun P : MonicDeg (F := ZMod 3) (n - 1) =>
          goodT (canon P))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hgoodiff P
  have hfiberwise := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun P : MonicDeg (F := ZMod 3) (n - 1) => goodT (canon P)))
    (f := canon) (t := (Finset.univ : Finset (∀ L : ι, Res L)))
    (fun P _ => Finset.mem_univ _)
  have hterm : ∀ b : (∀ L : ι, Res L),
      (Finset.univ.filter (fun P : MonicDeg (F := ZMod 3) (n - 1) =>
        goodT (canon P) ∧ canon P = b)).card
        = if goodT b then 3 ^ ((n - 1) - ∑ L ∈ S, L.natDegree) else 0 := by
    intro b
    by_cases hb : goodT b
    · rw [if_pos hb]
      have hset : (Finset.univ.filter (fun P : MonicDeg (F := ZMod 3) (n - 1) =>
            goodT (canon P) ∧ canon P = b))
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
          goodT (canon P) ∧ canon P = b)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro P _
        rintro ⟨h1, h2⟩
        exact hb (h2 ▸ h1)
      rw [hempty]
      simp
  have hsum_eq : Nat.card {P : MonicDeg (F := ZMod 3) (n - 1) //
        ∀ L ∈ S, ¬ L ∣ P.1 ∧ ¬ L ∣ F - P.1}
      = ∑ b : (∀ L : ι, Res L),
          if goodT b then 3 ^ ((n - 1) - ∑ L ∈ S, L.natDegree) else 0 := by
    rw [hcard1, hfiberwise]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [show (Finset.univ.filter (fun P : MonicDeg (F := ZMod 3) (n - 1) =>
          goodT (canon P))).filter (fun P => canon P = b)
        = Finset.univ.filter (fun P : MonicDeg (F := ZMod 3) (n - 1) =>
            goodT (canon P) ∧ canon P = b) from by
      ext P
      simp]
    exact hterm b
  have hsum_const : (∑ b : (∀ L : ι, Res L),
        if goodT b then 3 ^ ((n - 1) - ∑ L ∈ S, L.natDegree) else 0)
      = Nat.card {b : (∀ L : ι, Res L) // goodT b} *
          3 ^ ((n - 1) - ∑ L ∈ S, L.natDegree) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hcount : Nat.card {b : (∀ L : ι, Res L) // goodT b}
      = ∏ L : ι, (3 ^ L.1.natDegree - (if L.1 ∣ F then 1 else 2)) := by
    have h1 : Nat.card {b : (∀ L : ι, Res L) // goodT b}
        = Nat.card (∀ L : ι, {r : Res L //
            (r : (ZMod 3)[X]) ≠ 0 ∧ (r : (ZMod 3)[X]) ≠ F %ₘ L.1}) :=
      Nat.card_congr (Equiv.subtypePiEquivPi (p := fun L (r : Res L) =>
        (r : (ZMod 3)[X]) ≠ 0 ∧ (r : (ZMod 3)[X]) ≠ F %ₘ L.1))
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_pi]
    refine Finset.prod_congr rfl (fun L _ => ?_)
    rw [← Nat.card_eq_fintype_card]
    let a : Res L := 0
    let b : Res L := ⟨F %ₘ L.1, modByMonic_mem_degreeLT (mem_smallIrred.mp L.2).1⟩
    have hiff : ∀ r : Res L,
        ((r : (ZMod 3)[X]) ≠ 0 ∧ (r : (ZMod 3)[X]) ≠ F %ₘ L.1) ↔ (r ≠ a ∧ r ≠ b) := by
      intro r
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h1 (congrArg Subtype.val h), fun h => h2 (congrArg Subtype.val h)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h1 (Subtype.ext h), fun h => h2 (Subtype.ext h)⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
    rw [card_degreeLT_ne_two (a := a) (b := b)]
    have hb : (a = b) ↔ L.1 ∣ F := by
      constructor
      · intro h
        exact (modByMonic_eq_zero_iff_dvd (mem_smallIrred.mp L.2).1).mp
          (Subtype.ext_iff.mp h).symm
      · intro h
        exact Subtype.ext ((modByMonic_eq_zero_iff_dvd (mem_smallIrred.mp L.2).1).mpr h).symm
    by_cases hF : L.1 ∣ F
    · rw [if_pos (hb.mpr hF), if_pos hF]
    · rw [if_neg (fun h => hF (hb.mp h)), if_neg hF]
  have hprod : (∏ L : ι, (3 ^ L.1.natDegree - (if L.1 ∣ F then 1 else 2)))
      = ∏ L ∈ S, (3 ^ L.natDegree - (if L ∣ F then 1 else 2)) := by
    have hattach : S.attach = (Finset.univ : Finset ι) := by
      ext L
      simp
    rw [← hattach, ← Finset.prod_attach S
      (fun L => 3 ^ L.natDegree - (if L ∣ F then 1 else 2))]
  rw [hsum_eq, hsum_const, hcount, hprod]
  exact Nat.mul_comm _ _

/-- 一般目标的小因子截断筛：显式正下界。 -/
theorem card_good_general_lower {F : (ZMod 3)[X]} (hF : F.Monic) {n : ℕ}
    (hFn : F.natDegree = n) {z : ℕ}
    (hsum : (∑ L ∈ smallIrred z, L.natDegree) ≤ n - 1) :
    (1 / (10 ^ 6 * ((z : ℚ) + 1) ^ 2)) * (3 : ℚ) ^ (n - 1)
      ≤ (Nat.card {P : MonicDeg (F := ZMod 3) (n - 1) //
          ∀ L ∈ smallIrred z, ¬ L ∣ P.1 ∧ ¬ L ∣ F - P.1} : ℚ) := by
  classical
  set d : ℕ := ∑ L ∈ smallIrred z, L.natDegree with hd
  set Pnat : ℕ := ∏ L ∈ smallIrred z,
    (3 ^ L.natDegree - (if L ∣ F then 1 else 2)) with hPnat
  have hc : ∀ L ∈ smallIrred z, (if L ∣ F then 1 else 2) ≤ 3 ^ L.natDegree := by
    intro L hL
    have hirr := (mem_smallIrred.mp hL).2.1
    have hpos : 0 < L.natDegree := hirr.natDegree_pos
    have h3 : 3 ≤ 3 ^ L.natDegree := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ L.natDegree := Nat.pow_le_pow_right (by norm_num) hpos
    have hcL : (if L ∣ F then 1 else 2) ≤ 2 := by
      by_cases h : L ∣ F <;> simp [h]
    omega
  have hcast : (Nat.card {P : MonicDeg (F := ZMod 3) (n - 1) //
        ∀ L ∈ smallIrred z, ¬ L ∣ P.1 ∧ ¬ L ∣ F - P.1} : ℚ)
      = (3 : ℚ) ^ ((n - 1) - d) * (Pnat : ℚ) := by
    rw [card_good_general hF hFn hsum, hd, hPnat]
    push_cast
    ring
  have hP : (Pnat : ℚ) = (3 : ℚ) ^ d *
      ∏ L ∈ smallIrred z,
        (1 - (if L ∣ F then (1 : ℚ) else 2) / 3 ^ L.natDegree) := by
    rw [hPnat, hd]
    simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_ofNat] using
      (prod_nat_sub_cast (smallIrred z) (fun L => L.natDegree)
        (fun L => if L ∣ F then 1 else 2) hc)
  have hle_local : (∏ L ∈ smallIrred z, localDensityBase L.natDegree) ≤
      ∏ L ∈ smallIrred z,
        (1 - (if L ∣ F then (1 : ℚ) else 2) / 3 ^ L.natDegree) := by
    refine Finset.prod_le_prod₀ (fun L hL => ?_) (fun L hL => ?_)
    · exact le_of_lt (localDensityBase_pos (mem_smallIrred.mp hL).2.1.natDegree_pos)
    · have h3 : (0 : ℚ) < 3 ^ L.natDegree := by positivity
      have hcL : (if L ∣ F then (1 : ℚ) else 2) ≤ 2 := by
        by_cases h : L ∣ F <;> simp [h]
      have hdiv : (if L ∣ F then (1 : ℚ) else 2) / 3 ^ L.natDegree ≤
          2 / 3 ^ L.natDegree := div_le_div_of_nonneg_right hcL (le_of_lt h3)
      have := sub_le_sub_left hdiv 1
      simpa [localDensityBase] using this
  have hbase : (∏ L ∈ smallIrred z, localDensityBase L.natDegree) =
      smallLocalProduct z := by
    rw [prod_smallIrred_Icc z localDensityBase]
    rfl
  have hQ : 1 / (10 ^ 6 * ((z : ℚ) + 1) ^ 2) ≤
      ∏ L ∈ smallIrred z, localDensityBase L.natDegree := by
    rw [hbase]
    exact smallLocalProduct_lower_final z
  have hPlocal : 1 / (10 ^ 6 * ((z : ℚ) + 1) ^ 2) ≤
      ∏ L ∈ smallIrred z,
        (1 - (if L ∣ F then (1 : ℚ) else 2) / 3 ^ L.natDegree) :=
    hQ.trans hle_local
  calc (1 / (10 ^ 6 * ((z : ℚ) + 1) ^ 2)) * (3 : ℚ) ^ (n - 1)
      = (3 : ℚ) ^ (n - 1) * (1 / (10 ^ 6 * ((z : ℚ) + 1) ^ 2)) := by ring
    _ ≤ (3 : ℚ) ^ (n - 1) *
          ∏ L ∈ smallIrred z,
            (1 - (if L ∣ F then (1 : ℚ) else 2) / 3 ^ L.natDegree) :=
        mul_le_mul_of_nonneg_left hPlocal (by positivity)
    _ = (3 : ℚ) ^ ((n - 1) - d) * ((3 : ℚ) ^ d *
          ∏ L ∈ smallIrred z,
            (1 - (if L ∣ F then (1 : ℚ) else 2) / 3 ^ L.natDegree)) := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega
    _ = (3 : ℚ) ^ ((n - 1) - d) * (Pnat : ℚ) := by rw [hP]
    _ = (Nat.card {P : MonicDeg (F := ZMod 3) (n - 1) //
          ∀ L ∈ smallIrred z, ¬ L ∣ P.1 ∧ ¬ L ∣ F - P.1} : ℚ) := hcast.symm

-- 公理审计
#print axioms card_good_general
#print axioms card_good_general_lower

end FormalDerivativeParity
