import FormalDerivativeElementary.SquarefreePairsExamples
import Mathlib.Data.Nat.Count
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# E2 的全局计数起点：整数区间上的有限素位筛

对有限素数集 `S`，模数为 `M=∏p∈S p²`，好点要求 `p²∣x` 与 `p²∣x+1`
在所有 `p∈S` 处都不成立。本模块只处理有限窗口，不声称已经控制窗口外的大素数。
-/

namespace FormalDerivativeElementary

open Finset Nat

/-- 有限素数集的平方模数 `∏ p²`。 -/
def squarefreePairModulus (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ 2

theorem squarefreePairModulus_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < squarefreePairModulus S := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.Prime.pos (hS p hp)) 2

/-- `x` 在 `S` 中每个素数处都避开 `0` 与 `-1 mod p²`。 -/
def IntSquarefreePairAvoids (S : Finset ℕ) (x : ℕ) : Prop :=
  ∀ p ∈ S, x % p ^ 2 ≠ 0 ∧ (x + 1) % p ^ 2 ≠ 0

theorem intSquarefreePairAvoids_iff_dvd (S : Finset ℕ) (x : ℕ) :
    IntSquarefreePairAvoids S x ↔
      ∀ p ∈ S, ¬p ^ 2 ∣ x ∧ ¬p ^ 2 ∣ x + 1 := by
  simp only [IntSquarefreePairAvoids, Nat.dvd_iff_mod_eq_zero, ne_eq]

instance (S : Finset ℕ) (x : ℕ) : Decidable (IntSquarefreePairAvoids S x) := by
  unfold IntSquarefreePairAvoids
  infer_instance

/-- `[0,N)` 中满足有限窗口条件的点数。 -/
def intSquarefreePairWindowCount (S : Finset ℕ) (N : ℕ) : ℕ :=
  #{x ∈ range N | IntSquarefreePairAvoids S x}

/-- 模 `M` 的自然代表 `r` 是好剩余类。 -/
def intSquarefreePairGoodResidue (S : Finset ℕ) (r : ℕ) : Prop :=
  IntSquarefreePairAvoids S r

instance (S : Finset ℕ) (r : ℕ) : Decidable (intSquarefreePairGoodResidue S r) := by
  unfold intSquarefreePairGoodResidue
  infer_instance

/-- 一个完整模周期中的好类数。 -/
def intSquarefreePairGoodCount (S : Finset ℕ) : ℕ :=
  #{r ∈ range (squarefreePairModulus S) | intSquarefreePairGoodResidue S r}

/-- `p²∣M` for every `p∈S`. -/
theorem sq_dvd_squarefreePairModulus (S : Finset ℕ) {p : ℕ} (hp : p ∈ S) :
    p ^ 2 ∣ squarefreePairModulus S :=
  Finset.dvd_prod_of_mem (fun q => q ^ 2) hp

/-- 局部条件在给模数乘上一个倍数后不变。 -/
private theorem avoids_of_mod_eq (S : Finset ℕ) {x y : ℕ}
    (hxy : x % squarefreePairModulus S = y % squarefreePairModulus S) :
    IntSquarefreePairAvoids S x ↔ IntSquarefreePairAvoids S y := by
  have hxyMod : x ≡ y [MOD squarefreePairModulus S] := hxy
  have hM : (squarefreePairModulus S : ℤ) ∣ (y : ℤ) - (x : ℤ) :=
    Nat.modEq_iff_dvd.mp hxyMod
  have hmod : ∀ d, d ∣ squarefreePairModulus S → x ≡ y [MOD d] :=
    fun d hd => hxyMod.of_dvd hd
  have hdiv : ∀ (d : ℕ), d ∣ squarefreePairModulus S → (d ∣ x ↔ d ∣ y) := by
    intro d hd
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun hx => (hmod d hd).symm.trans hx,
      fun hy => (hmod d hd).trans hy⟩
  have hdiv1 : ∀ (d : ℕ), d ∣ squarefreePairModulus S →
      (d ∣ x + 1 ↔ d ∣ y + 1) := by
    intro d hd
    have hmod1 : x + 1 ≡ y + 1 [MOD d] := (hxyMod.add_right 1).of_dvd hd
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun hx => hmod1.symm.trans hx, fun hy => hmod1.trans hy⟩
  constructor
  · intro hx
    apply (intSquarefreePairAvoids_iff_dvd S y).mpr
    intro p hpS
    have hp := sq_dvd_squarefreePairModulus S hpS
    have hx' := intSquarefreePairAvoids_iff_dvd S x |>.mp hx
    exact ⟨fun hpy => (hx' p hpS).1 ((hdiv _ hp).mpr hpy),
      fun hpy => (hx' p hpS).2 ((hdiv1 _ hp).mpr hpy)⟩
  · intro hy
    apply (intSquarefreePairAvoids_iff_dvd S x).mpr
    intro p hpS
    have hp := sq_dvd_squarefreePairModulus S hpS
    have hy' := intSquarefreePairAvoids_iff_dvd S y |>.mp hy
    exact ⟨fun hpx => (hy' p hpS).1 ((hdiv _ hp).mp hpx),
      fun hpx => (hy' p hpS).2 ((hdiv1 _ hp).mp hpx)⟩

/-- `Nat.count_modEq_card` 的有限集版本：一个剩余类在 `[0,N)` 中出现
`N/M` 次，若它落在余数段则再多一次。 -/
theorem card_filter_modEq_range (M N r : ℕ) (hM : 0 < M) (hr : r < M) :
    #{x ∈ range N | x % M = r} = N / M + if r < N % M then 1 else 0 := by
  have hcount := Nat.count_modEq_card N hM r
  rw [Nat.count_eq_card_filter_range] at hcount
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using hcount

/-- 按模 `M` 的剩余类分纤维计数。 -/
theorem intSquarefreePairWindowCount_eq_sum_residues (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    intSquarefreePairWindowCount S N =
      ∑ r ∈ range (squarefreePairModulus S),
        if intSquarefreePairGoodResidue S r then
          N / squarefreePairModulus S + if r < N % squarefreePairModulus S then 1 else 0
        else 0 := by
  let M := squarefreePairModulus S
  have hM : 0 < M := squarefreePairModulus_pos hS
  calc
    intSquarefreePairWindowCount S N =
        ∑ r ∈ range M, #{x ∈ range N |
          IntSquarefreePairAvoids S x ∧ x % M = r} := by
      change #(filter (IntSquarefreePairAvoids S) (range N)) = _
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun x => x % M) (s := filter (IntSquarefreePairAvoids S) (range N))
        (t := range M) (fun x hx => Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.mod_lt x hM)))
      rw [hfib]
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxN, hxavoid⟩, hxr⟩
        exact ⟨hxN, hxavoid, hxr⟩
      · rintro ⟨hxN, hxavoid, hxr⟩
        exact ⟨⟨hxN, hxavoid⟩, hxr⟩
    _ = ∑ r ∈ range M, if intSquarefreePairGoodResidue S r then
          #{x ∈ range N | x % M = r} else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrM : r < M := Finset.mem_range.mp hr
      by_cases hgood : intSquarefreePairGoodResidue S r
      · rw [ite_eq_left hgood]
        have heq : {x ∈ range N | IntSquarefreePairAvoids S x ∧ x % M = r} =
            {x ∈ range N | x % M = r} := by
          ext x
          simp only [Finset.mem_filter]
          constructor
          · intro hx; exact ⟨hx.1, hx.2.2⟩
          · intro hx
            have hxr : x % M = r := hx.2
            have hxr' : x % M = r % M := by rw [hxr, Nat.mod_eq_of_lt hrM]
            exact ⟨hx.1, (avoids_of_mod_eq S hxr').mpr hgood, hxr⟩
        rw [heq]
      · rw [ite_eq_right hgood]
        have heq : {x ∈ range N | IntSquarefreePairAvoids S x ∧ x % M = r} = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_range] at hx
          have hxr' : x % M = r % M := by
            rw [hx.2.2, Nat.mod_eq_of_lt hrM]
          exact hgood ((avoids_of_mod_eq S hxr').mp hx.2.1)
        rw [heq]
        simp
    _ = ∑ r ∈ range M, if intSquarefreePairGoodResidue S r then
          N / M + if r < N % M then 1 else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      by_cases hgood : intSquarefreePairGoodResidue S r
      · rw [ite_eq_left hgood, ite_eq_left hgood,
          card_filter_modEq_range M N r hM (Finset.mem_range.mp hr)]
      · rw [ite_eq_right hgood, ite_eq_right hgood]

/-- 完整周期主项加上前 `N % M` 个剩余类中的附加计数。 -/
theorem intSquarefreePairWindowCount_eq_full_cycles_add_remainder
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    intSquarefreePairWindowCount S N =
      (N / squarefreePairModulus S) * intSquarefreePairGoodCount S +
        #{r ∈ range (N % squarefreePairModulus S) |
          intSquarefreePairGoodResidue S r} := by
  let M := squarefreePairModulus S
  have hM : 0 < M := squarefreePairModulus_pos hS
  rw [intSquarefreePairWindowCount_eq_sum_residues S hS N]
  calc
    ∑ r ∈ range M, (if intSquarefreePairGoodResidue S r then
        N / M + if r < N % M then 1 else 0 else 0) =
        ∑ r ∈ range M, ((if intSquarefreePairGoodResidue S r then N / M else 0) +
          if intSquarefreePairGoodResidue S r ∧ r < N % M then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hgood : intSquarefreePairGoodResidue S r <;>
        by_cases hr : r < N % M <;> simp [hgood, hr]
    _ = (N / M) * intSquarefreePairGoodCount S +
        #{r ∈ range (N % M) | intSquarefreePairGoodResidue S r} := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [show (∑ r ∈ range M,
              (if intSquarefreePairGoodResidue S r then N / M else 0)) =
            (N / M) * #{r ∈ range M | intSquarefreePairGoodResidue S r} by
          simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
          rw [mul_comm]]
        rfl
      · rw [Finset.sum_boole]
        change #{r ∈ range M | intSquarefreePairGoodResidue S r ∧ r < N % M} = _
        have hrem : N % M < M := Nat.mod_lt N hM
        rw [← Finset.filter_filter]
        apply congrArg Finset.card
        ext r
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨hrM, hgood⟩, hrN⟩
          exact ⟨hrN, hgood⟩
        · rintro ⟨hrN, hgood⟩
          exact ⟨⟨hrN.trans hrem, hgood⟩, hrN⟩

/-- 余数段的贡献介于 `0` 与 `N % M` 之间。 -/
theorem intSquarefreePairWindowCount_sub_full_cycles_le
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    intSquarefreePairWindowCount S N -
        (N / squarefreePairModulus S) * intSquarefreePairGoodCount S ≤
      N % squarefreePairModulus S := by
  rw [intSquarefreePairWindowCount_eq_full_cycles_add_remainder S hS N]
  simp only [Nat.add_sub_cancel_left]
  simpa only [Finset.card_range] using Finset.card_filter_le
    (range (N % squarefreePairModulus S)) (intSquarefreePairGoodResidue S)

@[simp] theorem squarefreePairModulus_empty : squarefreePairModulus ∅ = 1 := by
  simp [squarefreePairModulus]

@[simp] theorem intSquarefreePairGoodCount_empty :
    intSquarefreePairGoodCount ∅ = 1 := by
  decide

theorem squarefreePairModulus_singleton_two :
    squarefreePairModulus {2} = 4 := by decide

theorem intSquarefreePairGoodCount_singleton_two :
    intSquarefreePairGoodCount {2} = 2 := by decide

theorem squarefreePairModulus_pair_two_three :
    squarefreePairModulus {2, 3} = 36 := by decide

theorem intSquarefreePairGoodCount_pair_two_three :
    intSquarefreePairGoodCount {2, 3} = 14 := by decide

theorem intSquarefreePairWindowCount_two_ten :
    intSquarefreePairWindowCount {2} 10 = 5 := by decide

end FormalDerivativeElementary
