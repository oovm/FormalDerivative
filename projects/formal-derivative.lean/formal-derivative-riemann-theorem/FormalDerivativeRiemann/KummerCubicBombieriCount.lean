import FormalDerivativeRiemann.KummerCubicBombieriVanishing

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 的点计数准备（逻辑块 S8b-4a）

* `exists_primitiveCubeRoot`：`3 ∣ #F − 1` 时 `F` 含本原三次单位根 `ω`（`ω²+ω+1=0`）；
* `omega_cube`、`mul_omega_cube`、`mul_omega_sq_cube`：`ω³ = 1` 与立方不变性；
* 非零 `y` 的轨道 `{y, ωy, ω²y}` 三点互异；
* **`fiber_card`**：对每个 `x`，纤维 `{y : y³ = D(x)}` 的基数只有 `0, 1, 3` 三种，
  且等于 `3` 当且仅当纤维非空且 `D(x) ≠ 0`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `3 ∣ #F − 1` 时 `F` 含本原三次单位根。 -/
theorem exists_primitiveCubeRoot (h3 : 3 ∣ Fintype.card F - 1) :
    ∃ ω : F, ω ^ 2 + ω + 1 = 0 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hcard : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  rw [hcard] at hg
  have hpos : 0 < Fintype.card F - 1 := by
    have := Fintype.one_lt_card (α := F)
    omega
  have h3pos : 0 < (Fintype.card F - 1) / 3 :=
    Nat.div_pos (Nat.le_of_dvd hpos h3) (by norm_num)
  have hmul : (Fintype.card F - 1) / 3 * 3 = Fintype.card F - 1 :=
    Nat.div_mul_cancel h3
  obtain ⟨ω, hω⟩ : ∃ ω : F, ω = (g : F) ^ ((Fintype.card F - 1) / 3) := ⟨_, rfl⟩
  subst hω
  refine ⟨(g : F) ^ ((Fintype.card F - 1) / 3), ?_⟩
  have hz3 : ((g : F) ^ ((Fintype.card F - 1) / 3)) ^ 3 = 1 := by
    rw [← pow_mul, hmul]
    have hgu : ((g : F)) ^ orderOf g = 1 := by
      have := pow_orderOf_eq_one g
      rw [← Units.val_pow_eq_pow_val, this]
      rfl
    rwa [hg] at hgu
  have hz1 : ((g : F) ^ ((Fintype.card F - 1) / 3)) ≠ 1 := by
    intro h1
    have hunit : g ^ ((Fintype.card F - 1) / 3) = 1 := by
      apply Units.ext
      simpa using h1
    have hdvd : orderOf g ∣ (Fintype.card F - 1) / 3 :=
      orderOf_dvd_iff_pow_eq_one.mpr hunit
    rw [hg] at hdvd
    have hlt : (Fintype.card F - 1) / 3 < Fintype.card F - 1 :=
      Nat.div_lt_self hpos (by norm_num)
    exact absurd hdvd (Nat.not_dvd_of_pos_of_lt h3pos hlt)
  have hfac : (((g : F) ^ ((Fintype.card F - 1) / 3)) - 1)
      * (((g : F) ^ ((Fintype.card F - 1) / 3)) ^ 2
        + (g : F) ^ ((Fintype.card F - 1) / 3) + 1) = 0 := by
    have hsub : ((g : F) ^ ((Fintype.card F - 1) / 3)) ^ 3 - 1 = 0 := by
      rw [hz3]; ring
    rwa [show ((g : F) ^ ((Fintype.card F - 1) / 3)) ^ 3 - 1
        = (((g : F) ^ ((Fintype.card F - 1) / 3)) - 1)
          * (((g : F) ^ ((Fintype.card F - 1) / 3)) ^ 2
            + (g : F) ^ ((Fintype.card F - 1) / 3) + 1) by ring] at hsub
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd (sub_eq_zero.mp h) hz1
  · exact h

section Orbits

variable {ω : F} (hω : ω ^ 2 + ω + 1 = 0)

include hω

/-- `ω³ = 1`。 -/
theorem omega_cube : ω ^ 3 = 1 := by
  have h : ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by ring
  rw [hω, mul_zero] at h
  exact sub_eq_zero.mp h

/-- `ω ≠ 1`（需 `char ≠ 3`）。 -/
theorem omega_ne_one (h3F : (3 : F) ≠ 0) : ω ≠ 1 := by
  intro h
  rw [h] at hω
  norm_num at hω
  exact h3F hω

/-- `ω² ≠ 1`（需 `char ≠ 3`）。 -/
theorem omega_sq_ne_one (h3F : (3 : F) ≠ 0) : ω ^ 2 ≠ 1 := by
  intro h
  have hcube := omega_cube hω
  have h1 : ω = 1 := by
    calc ω = ω * 1 := (mul_one ω).symm
      _ = ω * ω ^ 2 := by rw [h]
      _ = ω ^ 3 := by ring
      _ = 1 := hcube
  exact omega_ne_one hω h3F h1

/-- `(ωy)³ = y³`。 -/
theorem mul_omega_cube (y : F) : (ω * y) ^ 3 = y ^ 3 := by
  rw [mul_pow, omega_cube hω, one_mul]

/-- `(ω²y)³ = y³`。 -/
theorem mul_omega_sq_cube (y : F) : (ω ^ 2 * y) ^ 3 = y ^ 3 := by
  rw [mul_pow]
  have h : (ω ^ 2) ^ 3 = 1 := by
    rw [show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, omega_cube hω, one_pow]
  rw [h, one_mul]

/-- 非零元的轨道三点互异：`y ≠ ωy`、`ωy ≠ ω²y`、`y ≠ ω²y`。 -/
theorem orbit_pairwise (h3F : (3 : F) ≠ 0) {y : F} (hy : y ≠ 0) :
    y ≠ ω * y ∧ ω * y ≠ ω ^ 2 * y ∧ y ≠ ω ^ 2 * y := by
  have hω0 : ω ≠ 0 := by
    intro h
    have := omega_cube hω
    rw [h] at this
    norm_num at this
  constructor
  · intro h
    exact omega_ne_one hω h3F (mul_right_cancel₀ hy (by rw [h.symm, one_mul]))
  constructor
  · intro h
    have h1 : ω * y = ω * ω * y := by rw [h]; ring
    have h2 : ω = ω * ω := mul_right_cancel₀ hy h1
    have h3 : 1 = ω := by
      have hc := congrArg (· * ω⁻¹) h2
      rw [mul_inv_cancel₀ hω0] at hc
      rwa [mul_assoc, mul_inv_cancel₀ hω0, mul_one] at hc
    exact omega_ne_one hω h3F h3.symm
  · intro h
    exact omega_sq_ne_one hω h3F (mul_right_cancel₀ hy (by rw [h.symm, one_mul]))

end Orbits

/-- 纤维 `{y : y³ = D(x)}` 的基数只有 `0, 1, 3`；等于 `3` 当且仅当非空且 `D(x) ≠ 0`。 -/
theorem fiber_card (D : F[X]) (x : F) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (h3F : (3 : F) ≠ 0) :
    let fib := Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)
    fib.card = 0 ∨ fib.card = 1 ∨ fib.card = 3 := by
  classical
  set fib := Finset.univ.filter (fun y : F => y ^ 3 = D.eval x) with hfib
  -- 次数界：纤维 ≤ 3
  have hle3 : fib.card ≤ 3 := by
    have hfib_eq : fib = Finset.univ.filter
        (fun y : F => (X ^ 3 - C (D.eval x) : F[X]).eval y = 0) := by
      apply Finset.filter_congr
      intro y _
      simp [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, sub_eq_zero]
    rw [hfib_eq]
    have hp : (X ^ 3 - C (D.eval x) : F[X]) ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun p : F[X] => p.coeff 3) h0
      simp at hcoeff
    have hdeg : (X ^ 3 - C (D.eval x) : F[X]).natDegree ≤ 3 := by
      have h := Polynomial.natDegree_sub_le (X ^ 3 : F[X]) (C (D.eval x))
      have h1 : (X ^ 3 : F[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
      have h2 : (C (D.eval x) : F[X]).natDegree ≤ 0 := by
        rw [Polynomial.natDegree_C]
      omega
    exact (rootCount_le_natDegree (X ^ 3 - C (D.eval x)) hp).trans hdeg
  by_cases hempty : fib = ∅
  · exact Or.inl (by rw [hempty]; rfl)
  · have hne : fib.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    by_cases h0 : (0 : F) ∈ fib
    · have hsingle : fib = {0} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨h0, ?_⟩
        intro y hy
        have hy3 : y ^ 3 = D.eval x := (Finset.mem_filter.mp hy).2
        have h03 : (0 : F) ^ 3 = D.eval x := (Finset.mem_filter.mp h0).2
        have hy0 : y ^ 3 = 0 := by rw [hy3, ← h03, zero_pow (by norm_num : (3 : ℕ) ≠ 0)]
        exact eq_zero_of_pow_eq_zero hy0
      exact Or.inr (Or.inl (by rw [hsingle]; rfl))
    · obtain ⟨y, hy⟩ := hne
      have hy3 : y ^ 3 = D.eval x := (Finset.mem_filter.mp hy).2
      have hy0 : y ≠ 0 := by
        intro h
        exact h0 (by rw [← h]; exact hy)
      have hpw := orbit_pairwise hω h3F hy0
      have hy1 : y ∉ ({ω * y, ω ^ 2 * y} : Finset F) := by
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact not_or.mpr ⟨hpw.1, hpw.2.2⟩
      have hy2 : ω * y ∉ ({ω ^ 2 * y} : Finset F) := by
        rw [Finset.mem_singleton]
        exact hpw.2.1
      have hcard : ({y, ω * y, ω ^ 2 * y} : Finset F).card = 3 := by
        rw [Finset.card_insert_of_notMem hy1, Finset.card_insert_of_notMem hy2,
          Finset.card_singleton]
      have hsub3 : ({y, ω * y, ω ^ 2 * y} : Finset F) ⊆ fib := by
        intro w hw
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hy
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [mul_omega_cube hω, hy3]⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [mul_omega_sq_cube hω, hy3]⟩
      have hge3 : 3 ≤ fib.card := by
        rw [← hcard]
        exact Finset.card_le_card hsub3
      exact Or.inr (Or.inr (by omega))


/-- **三点 Vandermonde**：互异 `y₁, y₂, y₃` 上二次式取零 ⇒ 三个系数全零。 -/
theorem vandermonde_cubic {y₁ y₂ y₃ a b c : F}
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃)
    (h1 : a + y₁ * b + y₁ ^ 2 * c = 0)
    (h2 : a + y₂ * b + y₂ ^ 2 * c = 0)
    (h3 : a + y₃ * b + y₃ ^ 2 * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have e12 : (y₁ - y₂) * (b + (y₁ + y₂) * c) = 0 := by
    linear_combination h1 - h2
  have e13 : (y₁ - y₃) * (b + (y₁ + y₃) * c) = 0 := by
    linear_combination h1 - h3
  have hb12 : b + (y₁ + y₂) * c = 0 := by
    rcases mul_eq_zero.mp e12 with h | h
    · exact absurd (sub_eq_zero.mp h) h12
    · exact h
  have hb13 : b + (y₁ + y₃) * c = 0 := by
    rcases mul_eq_zero.mp e13 with h | h
    · exact absurd (sub_eq_zero.mp h) h13
    · exact h
  have hc : c = 0 := by
    have hdiff : (y₁ + y₂) * c = (y₁ + y₃) * c := by
      linear_combination hb12 - hb13
    have hzero : (y₂ - y₃) * c = 0 := by
      linear_combination hdiff
    rcases mul_eq_zero.mp hzero with h | h
    · exact absurd (sub_eq_zero.mp h) h23
    · exact h
  have hb : b = 0 := by
    rw [hc, mul_zero, add_zero] at hb12
    exact hb12
  have ha : a = 0 := by
    have := h1
    rw [hb, hc] at this
    simpa using this
  exact ⟨ha, hb, hc⟩

/-- 纤维三点 + 辅助函数消失 ⇒ 三个分量在该 `x` 处全为零。 -/
theorem components_eq_zero_of_three_points {D : F[X]} {W : CFunc3 D} {x : F} {y₁ y₂ y₃ : F}
    (hd : y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃)
    (h1 : y₁ ^ 3 = D.eval x) (h2 : y₂ ^ 3 = D.eval x) (h3 : y₃ ^ 3 = D.eval x)
    (hv₁ : CFunc3.eval W x y₁ = 0) (hv₂ : CFunc3.eval W x y₂ = 0)
    (hv₃ : CFunc3.eval W x y₃ = 0) :
    W.A.eval x = 0 ∧ W.B.eval x = 0 ∧ W.C.eval x = 0 := by
  have _ := h1
  have _ := h2
  have _ := h3
  have e1 : W.A.eval x + y₁ * W.B.eval x + y₁ ^ 2 * W.C.eval x = 0 := hv₁
  have e2 : W.A.eval x + y₂ * W.B.eval x + y₂ ^ 2 * W.C.eval x = 0 := hv₂
  have e3 : W.A.eval x + y₃ * W.B.eval x + y₃ ^ 2 * W.C.eval x = 0 := hv₃
  exact vandermonde_cubic hd.1 hd.2.1 hd.2.2 e1 e2 e3


/-- 纤维基数为 `1` 时 `D(x) = 0`。 -/
theorem fiber_card_eq_one_imp {D : F[X]} {x : F} {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (h3F : (3 : F) ≠ 0)
    (hcard : (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 1) :
    D.eval x = 0 := by
  classical
  by_contra hDx
  set fib := Finset.univ.filter (fun y : F => y ^ 3 = D.eval x) with hfibx
  have hpos : 0 < fib.card := by rw [hcard]; norm_num
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  have hy3 : y ^ 3 = D.eval x := (Finset.mem_filter.mp hy).2
  have hy0 : y ≠ 0 := by
    intro h
    apply hDx
    rw [← hy3, h]
    exact zero_pow (by norm_num : (3 : ℕ) ≠ 0)
  have hpw := orbit_pairwise hω h3F hy0
  have hy1 : y ∉ ({ω * y, ω ^ 2 * y} : Finset F) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact not_or.mpr ⟨hpw.1, hpw.2.2⟩
  have hy2 : ω * y ∉ ({ω ^ 2 * y} : Finset F) := by
    rw [Finset.mem_singleton]
    exact hpw.2.1
  have hcard3 : ({y, ω * y, ω ^ 2 * y} : Finset F).card = 3 := by
    rw [Finset.card_insert_of_notMem hy1, Finset.card_insert_of_notMem hy2,
      Finset.card_singleton]
  have hsub : ({y, ω * y, ω ^ 2 * y} : Finset F) ⊆ fib := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hy
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [mul_omega_cube hω, hy3]⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [mul_omega_sq_cube hω, hy3]⟩
  have hge : 3 ≤ fib.card := by
    rw [← hcard3]
    exact Finset.card_le_card hsub
  omega

/-- **点计数上界**：若 `W ≠ 0` 且 `W` 在全部曲线点上消失，则
`#{(x,y) : y³ = D(x)} ≤ poleOrder W + 4`。 -/
theorem pointCount_le {D : F[X]} (hD : D.natDegree = 4) {W : CFunc3 D} (hW : W ≠ 0)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0)
    (hvan : ∀ x y : F, y ^ 3 = D.eval x → CFunc3.eval W x y = 0) :
    (Finset.univ.filter (fun p : F × F => p.2 ^ 3 = D.eval p.1)).card
      ≤ CFunc3.poleOrder W + 4 := by
  classical
  set S := Finset.univ.filter (fun p : F × F => p.2 ^ 3 = D.eval p.1) with hS
  -- 按第一坐标分层
  have hsplit : S.card
      = ∑ x : F, (S.filter (fun p : F × F => p.1 = x)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun p _ => Finset.mem_univ _)]
  -- 层与纤维等势
  have hfib_eq : ∀ x : F, (S.filter (fun p : F × F => p.1 = x)).card
      = (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card := by
    intro x
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_filter] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [← hp.2]
      exact hp.1
    · intro p hp q hq hpq
      rw [Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) hpq
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨(x, y), ?_, rfl⟩
      rw [Finset.mem_filter, hS, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hy.2⟩, rfl⟩
  -- 逐 `x` 的上界
  have hpoint : ∀ x : F, (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card
      ≤ 3 * (if (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3
          then 1 else 0)
        + (if D.eval x = 0 then 1 else 0) := by
    intro x
    set fib := Finset.univ.filter (fun y : F => y ^ 3 = D.eval x) with hfibx
    rcases fiber_card D x hω h3F with h | h | h
    · rw [h]
      split <;> split <;> omega
    · rw [h, if_neg (by norm_num : (1 : ℕ) ≠ 3)]
      have hDx := fiber_card_eq_one_imp hω h3F h
      rw [if_pos hDx]
    · rw [h, if_pos rfl]
      split <;> omega
  -- 求和装配
  have hsum_le : S.card
      ≤ 3 * (Finset.univ.filter (fun x : F =>
            (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3)).card
        + (Finset.univ.filter (fun x : F => D.eval x = 0)).card := by
    calc S.card = ∑ x : F, (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card := by
          rw [hsplit]
          exact Finset.sum_congr rfl (fun x _ => hfib_eq x)
      _ ≤ ∑ x : F, (3 * (if (Finset.univ.filter (fun y : F =>
              y ^ 3 = D.eval x)).card = 3 then 1 else 0)
            + (if D.eval x = 0 then 1 else 0)) :=
          Finset.sum_le_sum (fun x _ => hpoint x)
      _ = 3 * (Finset.univ.filter (fun x : F =>
              (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3)).card
            + (Finset.univ.filter (fun x : F => D.eval x = 0)).card := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.mul_sum]
            congr 1
            exact Finset.sum_boole _ _
          · exact Finset.sum_boole _ _
  -- 三点纤维处三个分量全零
  have hvan3 : ∀ x : F,
      (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3 →
      W.A.eval x = 0 ∧ W.B.eval x = 0 ∧ W.C.eval x = 0 := by
    intro x hx
    obtain ⟨y₁, y₂, y₃, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp hx
    have hy1 : y₁ ^ 3 = D.eval x := by
      have hm : y₁ ∈ Finset.univ.filter (fun y : F => y ^ 3 = D.eval x) := by
        rw [hset]; simp
      exact (Finset.mem_filter.mp hm).2
    have hy2 : y₂ ^ 3 = D.eval x := by
      have hm : y₂ ∈ Finset.univ.filter (fun y : F => y ^ 3 = D.eval x) := by
        rw [hset]; simp
      exact (Finset.mem_filter.mp hm).2
    have hy3 : y₃ ^ 3 = D.eval x := by
      have hm : y₃ ∈ Finset.univ.filter (fun y : F => y ^ 3 = D.eval x) := by
        rw [hset]; simp
      exact (Finset.mem_filter.mp hm).2
    exact components_eq_zero_of_three_points ⟨h12, h13, h23⟩ hy1 hy2 hy3
      (hvan x y₁ hy1) (hvan x y₂ hy2) (hvan x y₃ hy3)
  -- `W ≠ 0` ⇒ 某分量非零，且三次纤维数 ≤ 该分量零点数
  have hcomp : ∃ P : F[X], P ≠ 0 ∧ 3 * P.natDegree ≤ CFunc3.poleOrder W ∧
      (Finset.univ.filter (fun x : F =>
        (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3)).card
        ≤ (Finset.univ.filter (fun x : F => P.eval x = 0)).card := by
    have habc : W.A ≠ 0 ∨ W.B ≠ 0 ∨ W.C ≠ 0 := by
      by_contra h
      push_neg at h
      exact hW (CFunc3.ext h.1 h.2.1 h.2.2)
    have hfilter_le : ∀ P : F[X],
        (∀ x : F, (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3 →
          P.eval x = 0) →
        (Finset.univ.filter (fun x : F =>
          (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3)).card
          ≤ (Finset.univ.filter (fun x : F => P.eval x = 0)).card := by
      intro P hP
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hP x hx.2⟩
    rcases habc with hA | hB | hC
    · exact ⟨W.A, hA, CFunc3.three_mul_natDegree_le_poleOrder hD W,
        hfilter_le W.A (fun x hx => (hvan3 x hx).1)⟩
    · exact ⟨W.B, hB, by
        have h4 := CFunc3.four_add_three_mul_natDegree_le_poleOrder hD hB
        omega,
        hfilter_le W.B (fun x hx => (hvan3 x hx).2.1)⟩
    · exact ⟨W.C, hC, by
        have h8 := CFunc3.eight_add_three_mul_natDegree_le_poleOrder hD hC
        omega,
        hfilter_le W.C (fun x hx => (hvan3 x hx).2.2)⟩
  obtain ⟨P, hPne, hPdeg, hPzero⟩ := hcomp
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  have hProot : (Finset.univ.filter (fun x : F => P.eval x = 0)).card ≤ P.natDegree :=
    rootCount_le_natDegree P hPne
  have hDroot : (Finset.univ.filter (fun x : F => D.eval x = 0)).card ≤ 4 := by
    have := rootCount_le_natDegree D hD0
    rw [hD] at this
    exact this
  calc S.card ≤ 3 * (Finset.univ.filter (fun x : F =>
          (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card = 3)).card
        + (Finset.univ.filter (fun x : F => D.eval x = 0)).card := hsum_le
    _ ≤ 3 * (Finset.univ.filter (fun x : F => P.eval x = 0)).card
        + (Finset.univ.filter (fun x : F => D.eval x = 0)).card := by
        have := Nat.mul_le_mul_left 3 hPzero
        omega
    _ ≤ 3 * P.natDegree + 4 := by
        have := Nat.mul_le_mul_left 3 hProot
        omega
    _ ≤ CFunc3.poleOrder W + 4 := by omega

end FormalDerivativeRiemann