import FormalDerivativeParity.Estimates.FixedSieveBound
import Mathlib.Tactic

/-!
# 平方自由模数的根类计数：`x (N - r x) ≡ 0 (mod d)`

这是“可增长筛范围”的第一块代数底座。对平方自由模数

    d = ∏_{ℓ ∈ S} ℓ        （S 为互不相同的素数集），

把同余 `x * (N - r x) ≡ 0 (mod d)` 按素数分解，用中国剩余定理与
`ZMod.prodEquivPi` 把根类逐个坐标拆开。

## 局部根数

对素数 `ℓ`，方程 `x (N - r x) = 0` 在 `ZMod ℓ` 中的根数分四种情形：

| 条件 | 根类个数 |
|------|----------|
| `ℓ ∤ r`，`ℓ ∤ N` | `2`（`x = 0` 与 `x = N / r`） |
| `ℓ ∤ r`，`ℓ ∣ N` | `1`（两个根重合于 `0`） |
| `ℓ ∣ r`，`ℓ ∤ N` | `1`（只剩 `x = 0`） |
| `ℓ ∣ r`，`ℓ ∣ N` | `ℓ`（所有类都是根） |

因此当 `(d, r N) = 1` 时，根类总数恰为 `2 ^ |S| = 2 ^ ω(d)`；
当某些 `ℓ` 整除 `r N` 时，总数是 `∏_{ℓ ∈ S} localRootCount ℓ N r`。

## 范围说明

根类是**代数分支数**（每个筛素数两条分支），不是筛法实际允许的剩余类数。
筛法要同时排除 `q ≡ 0` 与 `N - r q ≡ 0`，允许类个数是

    ∏_{ℓ ∈ S} localAllowedCount ℓ N r，

在 `(d, r N) = 1` 时等于 `∏_{ℓ ∈ S} (ℓ - 2)`。两个计数不可混用：
根类总数用于说明二次同余的局部结构，筛估计用的是允许类密度。
区间计数的显式余项与“对 `r ∈ I` 求和后是否优于固定 105 筛”留待下一步；
本模块不宣称任何增长筛上界。
-/

namespace FormalDerivativeParity

open scoped BigOperators

set_option linter.style.haveILetI false

/-- 单个素数模的根类个数（`(ℓ, r N) = 1` 的两根情形）。 -/
theorem local_root_card_coprime {ℓ N r : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime)
    (hr : ¬ ℓ ∣ r) (hN : ¬ ℓ ∣ N) :
    Fintype.card {x : ZMod ℓ // x * ((N : ZMod ℓ) - (r : ZMod ℓ) * x) = 0} = 2 := by
  classical
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  have hr0 : (r : ZMod ℓ) ≠ 0 := fun h => hr ((ZMod.natCast_eq_zero_iff r ℓ).mp h)
  have hN0 : (N : ZMod ℓ) ≠ 0 := fun h => hN ((ZMod.natCast_eq_zero_iff N ℓ).mp h)
  have hroot : ∀ x : ZMod ℓ,
      x * ((N : ZMod ℓ) - (r : ZMod ℓ) * x) = 0 ↔
        x = 0 ∨ x = (N : ZMod ℓ) / (r : ZMod ℓ) := by
    intro x
    constructor
    · intro h
      rcases mul_eq_zero.mp h with hx | hx
      · exact Or.inl hx
      · right
        have hrx : (r : ZMod ℓ) * x = (N : ZMod ℓ) := (sub_eq_zero.mp hx).symm
        rw [eq_div_iff hr0, mul_comm]
        exact hrx
    · rintro (rfl | rfl)
      · simp
      · have h1 : (r : ZMod ℓ) * ((N : ZMod ℓ) / (r : ZMod ℓ)) = (N : ZMod ℓ) := by
          rw [mul_comm]
          exact div_mul_cancel₀ (N : ZMod ℓ) hr0
        rw [h1, sub_self, mul_zero]
  have hne : (0 : ZMod ℓ) ≠ (N : ZMod ℓ) / (r : ZMod ℓ) := by
    intro h
    apply hN0
    have := congrArg (fun t => t * (r : ZMod ℓ)) h
    simp only [zero_mul] at this
    rw [div_mul_cancel₀ _ hr0] at this
    exact this.symm
  rw [Fintype.card_subtype]
  have hset : (Finset.univ.filter (fun x : ZMod ℓ =>
      x * ((N : ZMod ℓ) - (r : ZMod ℓ) * x) = 0)) =
      {0, (N : ZMod ℓ) / (r : ZMod ℓ)} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact hroot x
  have hcard : (({0, (N : ZMod ℓ) / (r : ZMod ℓ)} : Finset (ZMod ℓ)).card) = 2 := by
    simp [hne]
  rwa [hset]

/-- 一般素数模的根类个数：按 `ℓ ∣ r`、`ℓ ∣ N` 分四种情形。 -/
theorem local_root_card_general {ℓ N r : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) :
    Fintype.card {x : ZMod ℓ // x * ((N : ZMod ℓ) - (r : ZMod ℓ) * x) = 0} =
      if ℓ ∣ r then (if ℓ ∣ N then ℓ else 1) else (if ℓ ∣ N then 1 else 2) := by
  classical
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  by_cases hr : ℓ ∣ r
  · by_cases hN : ℓ ∣ N
    · have hr0 : (r : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff r ℓ).mpr hr
      have hN0 : (N : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff N ℓ).mpr hN
      rw [ite_eq_left hr, ite_eq_left hN]
      rw [Fintype.card_subtype]
      have hset : (Finset.univ.filter (fun x : ZMod ℓ =>
          x * ((N : ZMod ℓ) - (r : ZMod ℓ) * x) = 0)) = Finset.univ := by
        ext x
        simp [hr0, hN0]
      rw [hset, Finset.card_univ, ZMod.card]
    · have hr0 : (r : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff r ℓ).mpr hr
      have hN0 : (N : ZMod ℓ) ≠ 0 := fun h => hN ((ZMod.natCast_eq_zero_iff N ℓ).mp h)
      rw [ite_eq_left hr, ite_eq_right hN]
      rw [Fintype.card_subtype]
      have hset : (Finset.univ.filter (fun x : ZMod ℓ =>
          x * ((N : ZMod ℓ) - (r : ZMod ℓ) * x) = 0)) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          rw [hr0, zero_mul, sub_zero] at h
          exact (mul_eq_zero.mp h).resolve_right hN0
        · intro hx
          rw [hx]
          simp
      rw [hset, Finset.card_singleton]
  · by_cases hN : ℓ ∣ N
    · have hr0 : (r : ZMod ℓ) ≠ 0 := fun h => hr ((ZMod.natCast_eq_zero_iff r ℓ).mp h)
      have hN0 : (N : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff N ℓ).mpr hN
      rw [ite_eq_right hr, ite_eq_left hN]
      rw [Fintype.card_subtype]
      have hset : (Finset.univ.filter (fun x : ZMod ℓ =>
          x * ((N : ZMod ℓ) - (r : ZMod ℓ) * x) = 0)) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          rcases mul_eq_zero.mp h with hx | hx
          · exact hx
          · have hrx : (r : ZMod ℓ) * x = 0 := by
              have h' := sub_eq_zero.mp hx
              rw [hN0] at h'
              exact h'.symm
            exact (mul_eq_zero.mp hrx).resolve_left hr0
        · intro hx
          rw [hx]
          simp [hN0]
      rw [hset, Finset.card_singleton]
    · rw [ite_eq_right hr, ite_eq_right hN]
      exact local_root_card_coprime hℓ hr hN

/-- 局部根类个数（与 `local_root_card_general` 的右端一致）。 -/
def localRootCount (ℓ N r : ℕ) : ℕ :=
  if ℓ ∣ r then (if ℓ ∣ N then ℓ else 1) else (if ℓ ∣ N then 1 else 2)

/-- 乘积环上的逐坐标根计数：总根数等于各坐标根数之积。 -/
theorem card_roots_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, CommRing (R i)] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (N r : ℕ) :
    Fintype.card {x : Π i, R i // ∀ i, x i * ((N : R i) - (r : R i) * x i) = 0} =
      ∏ i, Fintype.card {y : R i // y * ((N : R i) - (r : R i) * y) = 0} := by
  classical
  let e : {x : Π i, R i // ∀ i, x i * ((N : R i) - (r : R i) * x i) = 0} ≃
      (Π i, {y : R i // y * ((N : R i) - (r : R i) * y) = 0}) := {
    toFun := fun x i => ⟨x.1 i, x.2 i⟩
    invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
    left_inv := by intro x; ext i; rfl
    right_inv := by intro f; ext i; rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]

/-- 平方自由模数的根类总数：以 `ZMod.prodEquivPi`（中国剩余定理）拆成局部计数。 -/
theorem root_card_prod_of_local {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (N r : ℕ)
    (f : ℕ → ℕ) (hf : ∀ ℓ ∈ S,
      Nat.card {x : ZMod ℓ // x * ((N : ZMod ℓ) - (r : ZMod ℓ) * x) = 0} = f ℓ) :
    Nat.card {x : ZMod (∏ ℓ : S, (ℓ : ℕ)) //
        x * ((N : ZMod (∏ ℓ : S, (ℓ : ℕ))) -
          (r : ZMod (∏ ℓ : S, (ℓ : ℕ))) * x) = 0}
      = ∏ ℓ : S, f ℓ := by
  classical
  have hd0 : (∏ ℓ : S, (ℓ : ℕ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro ℓ _
    exact (hS ℓ ℓ.2).ne_zero
  haveI : NeZero (∏ ℓ : S, (ℓ : ℕ)) := ⟨hd0⟩
  haveI : ∀ ℓ : S, NeZero (ℓ : ℕ) := fun ℓ => ⟨(hS ℓ ℓ.2).ne_zero⟩
  have hpair : Pairwise (Function.onFun Nat.Coprime (fun ℓ : S => (ℓ : ℕ))) := by
    intro i j hij
    show Nat.Coprime (i : ℕ) (j : ℕ)
    rw [Nat.coprime_primes (hS i i.2) (hS j j.2)]
    intro h
    exact hij (Subtype.ext h)
  let e := ZMod.prodEquivPi (fun ℓ : S => (ℓ : ℕ)) hpair
  have hpi : Nat.card {f : Π ℓ : S, ZMod (ℓ : ℕ) //
      ∀ ℓ, f ℓ * ((N : ZMod (ℓ : ℕ)) - (r : ZMod (ℓ : ℕ)) * f ℓ) = 0} =
      ∏ ℓ : S, f ℓ := by
    rw [Nat.card_eq_fintype_card, card_roots_pi]
    refine Finset.prod_congr rfl (fun ℓ _ => ?_)
    rw [← Nat.card_eq_fintype_card]
    exact hf (ℓ : ℕ) ℓ.2
  have hpi' : Fintype.card {f : Π ℓ : S, ZMod (ℓ : ℕ) //
      ∀ ℓ, f ℓ * ((N : ZMod (ℓ : ℕ)) - (r : ZMod (ℓ : ℕ)) * f ℓ) = 0} =
      ∏ ℓ : S, f ℓ := by
    rw [← Nat.card_eq_fintype_card]
    exact hpi
  rw [Nat.card_eq_fintype_card, ← hpi']
  refine Fintype.card_congr ?_
  refine {
    toFun := fun x => ⟨fun ℓ => e x.1 ℓ, ?_⟩
    invFun := fun f => ⟨e.symm f.1, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro ℓ
    have h1 : (fun ℓ => e x.1 ℓ) ℓ *
        ((N : ZMod (ℓ : ℕ)) - (r : ZMod (ℓ : ℕ)) * (fun ℓ => e x.1 ℓ) ℓ) = 0 := by
      have h0 : e (x.1 * ((N : ZMod (∏ ℓ : S, (ℓ : ℕ))) -
          (r : ZMod (∏ ℓ : S, (ℓ : ℕ))) * x.1)) = 0 := by
        rw [x.2, map_zero]
      have h2 := congrFun h0 ℓ
      simpa only [map_mul, map_sub, map_natCast, Pi.mul_apply, Pi.sub_apply, Pi.zero_apply,
        Pi.natCast_apply] using h2
    exact h1
  · apply e.injective
    simp only [map_zero, map_mul, map_sub, map_natCast, RingEquiv.apply_symm_apply]
    ext ℓ
    exact f.2 ℓ
  · intro x
    apply Subtype.ext
    exact e.symm_apply_apply x.1
  · intro f
    apply Subtype.ext
    funext ℓ
    exact congrFun (RingEquiv.apply_symm_apply e f.1) ℓ

/-- `(d, r N)=1` 时平方自由模数的根类总数恰为 `2 ^ ω(d) = 2 ^ |S|`。 -/
theorem root_card_prod_coprime {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (N r : ℕ)
    (hrN : ∀ ℓ ∈ S, ¬ ℓ ∣ r * N) :
    Nat.card {x : ZMod (∏ ℓ : S, (ℓ : ℕ)) //
        x * ((N : ZMod (∏ ℓ : S, (ℓ : ℕ))) -
          (r : ZMod (∏ ℓ : S, (ℓ : ℕ))) * x) = 0}
      = 2 ^ S.card := by
  haveI : ∀ ℓ : S, NeZero (ℓ : ℕ) := fun ℓ => ⟨(hS ℓ ℓ.2).ne_zero⟩
  rw [root_card_prod_of_local hS N r (fun _ => 2) (fun ℓ hℓ => by
    haveI : NeZero ℓ := ⟨(hS ℓ hℓ).ne_zero⟩
    rw [Nat.card_eq_fintype_card]
    exact local_root_card_coprime (hS ℓ hℓ)
      (fun hd => hrN ℓ hℓ (dvd_mul_of_dvd_left hd N))
      (fun hd => hrN ℓ hℓ (dvd_mul_of_dvd_right hd r)))]
  simp

/-- 含 `ℓ ∣ r N` 情形的一般根类总数：逐素数局部根数之积。 -/
theorem root_card_prod_general {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (N r : ℕ) :
    Nat.card {x : ZMod (∏ ℓ : S, (ℓ : ℕ)) //
        x * ((N : ZMod (∏ ℓ : S, (ℓ : ℕ))) -
          (r : ZMod (∏ ℓ : S, (ℓ : ℕ))) * x) = 0}
      = ∏ ℓ : S, localRootCount (ℓ : ℕ) N r := by
  haveI : ∀ ℓ : S, NeZero (ℓ : ℕ) := fun ℓ => ⟨(hS ℓ ℓ.2).ne_zero⟩
  exact root_card_prod_of_local hS N r (fun ℓ => localRootCount ℓ N r)
    (fun ℓ hℓ => by
      haveI : NeZero ℓ := ⟨(hS ℓ hℓ).ne_zero⟩
      rw [Nat.card_eq_fintype_card]
      exact local_root_card_general (hS ℓ hℓ))

/-- 模 `ℓ` 的筛法允许类个数（含 `ℓ ∣ r` 的情形）：
`ℓ ∣ r` 且 `ℓ ∣ N` 时无允许类；`ℓ ∣ r` 且 `ℓ ∤ N` 时 `ℓ - 1`；
`ℓ ∤ r` 时仍为 `ℓ - 2 + 1_{ℓ ∣ N}`。 -/
def localAllowedCount (ℓ N r : ℕ) : ℕ :=
  if ℓ ∣ r then (if ℓ ∣ N then 0 else ℓ - 1)
  else ℓ - 2 + (if ℓ ∣ N then 1 else 0)

/-- 允许剩余类个数的局部上界，覆盖 `ℓ ∣ r` 的退化情形。 -/
theorem allowedResidues_card_le_general {ℓ N r : ℕ} (hℓ : ℓ.Prime) :
    (allowedResidues N r ℓ).card ≤ localAllowedCount ℓ N r := by
  classical
  by_cases hr : ℓ ∣ r
  · by_cases hN : ℓ ∣ N
    · rw [localAllowedCount, ite_eq_left hr, ite_eq_left hN]
      have hempty : allowedResidues N r ℓ = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨y, hy⟩
        rw [allowedResidues, Finset.mem_filter] at hy
        obtain ⟨-, -, hybad⟩ := hy
        apply hybad
        rcases Nat.lt_or_ge N (r * y) with hlt | hle
        · rw [Nat.sub_eq_zero_of_le hlt.le, Nat.zero_mod]
        · have hr0 : (r : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff r ℓ).mpr hr
          have hN0 : (N : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff N ℓ).mpr hN
          have hcast : ((N - r * y : ℕ) : ZMod ℓ) = 0 := by
            rw [Nat.cast_sub hle, Nat.cast_mul, hN0, hr0, zero_mul, sub_zero]
          exact Nat.mod_eq_zero_of_dvd
            ((ZMod.natCast_eq_zero_iff (N - r * y) ℓ).mp hcast)
      rw [hempty, Finset.card_empty]
    · rw [localAllowedCount, ite_eq_left hr, ite_eq_right hN]
      have hsub : allowedResidues N r ℓ ⊆ (Finset.range ℓ).erase 0 := by
        intro y hy
        rw [allowedResidues, Finset.mem_filter] at hy
        obtain ⟨hyr, hyne, -⟩ := hy
        exact Finset.mem_erase.mpr ⟨hyne, hyr⟩
      calc (allowedResidues N r ℓ).card ≤ ((Finset.range ℓ).erase 0).card :=
            Finset.card_le_card hsub
        _ = ℓ - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hℓ.pos), Finset.card_range]
  · rw [localAllowedCount, ite_eq_right hr]
    exact allowedResidues_card_le hℓ hr

/-- 若 `r ∣ N`，则每个 `r` 组至多一个候选：
`N - r q` 是素数且被 `r` 整除，故必等于 `r`。 -/
theorem validPairs_card_le_one_of_dvd {N r : ℕ} (hr : r.Prime) (hdvd : r ∣ N) :
    (validPairs N r).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro q1 hq1 q2 hq2
  rw [validPairs, Finset.mem_filter] at hq1 hq2
  obtain ⟨-, -, hpq1⟩ := hq1
  obtain ⟨-, -, hpq2⟩ := hq2
  have hdvd1 : r ∣ N - r * q1 := Nat.dvd_sub hdvd (Dvd.intro q1 rfl)
  have hdvd2 : r ∣ N - r * q2 := Nat.dvd_sub hdvd (Dvd.intro q2 rfl)
  have heq1 : N - r * q1 = r := ((Nat.prime_dvd_prime_iff_eq hr hpq1).mp hdvd1).symm
  have heq2 : N - r * q2 = r := ((Nat.prime_dvd_prime_iff_eq hr hpq2).mp hdvd2).symm
  have hb1 : r * q1 ≤ N := by
    have := hpq1.two_le
    omega
  have hb2 : r * q2 ≤ N := by
    have := hpq2.two_le
    omega
  have h1 : r * q1 = r * q2 := by omega
  exact Nat.eq_of_mul_eq_mul_left hr.pos h1

end FormalDerivativeParity
