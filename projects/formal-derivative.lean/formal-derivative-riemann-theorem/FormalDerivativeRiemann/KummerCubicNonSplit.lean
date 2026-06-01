import FormalDerivativeRiemann.KummerPointCount

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 非分裂底域的立方映射与奇数层点数（逻辑块 S43）

当 `3 ∤ #Fˣ`（等价于 `q ≢ 1 (mod 3)`）时，`Fˣ` 没有三阶元：
若 `w³ = 1`，则 `orderOf w ∣ 3` 且 `orderOf w ∣ #Fˣ`，故 `w = 1`。
于是 `y ↦ y³` 在整个 `F` 上单射（特征 3 时同样成立），从而是双射。

因此对任意 `D`，每条竖线 `x = const` 恰有一个 `y`，

`N_aff(y³ = D(x)) = q`。

特别地，若 `q ≡ 2 (mod 3)`，则所有奇数层 `j` 都满足
`#F_{q^j} ≡ 2 (mod 3)`，故 `N_aff^{(j)} = q^j`，
加上唯一无穷远点即 `N_j = q^j + 1`。偶数层才会出现非平凡三次特征贡献，
必须在 `F_{q²}` 上计算（S44）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `3 ∤ #Fˣ` 时，唯一的三次单位根是 `1`。 -/
theorem cube_unit_eq_one_of_not_dvd (h : ¬ 3 ∣ Fintype.card Fˣ)
    {w : Fˣ} (hw : w ^ 3 = 1) : w = 1 := by
  have hord3 : orderOf w ∣ 3 := orderOf_dvd_of_pow_eq_one hw
  have hordc : orderOf w ∣ Fintype.card Fˣ := orderOf_dvd_card (G := Fˣ)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hord3 with h1 | h3
  · exact orderOf_eq_one_iff.mp h1
  · have h3c : 3 ∣ Fintype.card Fˣ := h3 ▸ hordc
    exact absurd h3c h

/-- `3 ∤ #Fˣ` 时，立方映射在 `F` 上 injective。 -/
theorem cube_injective_of_not_dvd (h : ¬ 3 ∣ Fintype.card Fˣ) :
    Function.Injective (fun y : F => y ^ 3) := by
  intro y z hyz
  by_cases hy : y = 0
  · subst y
    have hz3 : z ^ 3 = 0 := by simpa using hyz.symm
    exact (eq_zero_of_pow_eq_zero hz3).symm
  · by_cases hz : z = 0
    · subst z
      have hy3 : y ^ 3 = 0 := by simpa using hyz
      exact absurd (eq_zero_of_pow_eq_zero hy3) hy
    · let u : Fˣ := Units.mk0 y hy
      let v : Fˣ := Units.mk0 z hz
      have huv : u ^ 3 = v ^ 3 := by
        apply Units.ext
        simpa [u, v] using hyz
      have hq : (u * v⁻¹) ^ 3 = 1 := by
        rw [mul_pow, inv_pow, huv, mul_inv_cancel (v ^ 3)]
      have h1 := cube_unit_eq_one_of_not_dvd h hq
      have huv' : u = v := by
        have := congrArg (fun w : Fˣ => w * v) h1
        simpa using this
      exact congrArg (fun w : Fˣ => (w : F)) huv'

/-- `3 ∤ #Fˣ` 时，立方映射在 `F` 上 surjective。 -/
theorem cube_surjective_of_not_dvd (h : ¬ 3 ∣ Fintype.card Fˣ) :
    Function.Surjective (fun y : F => y ^ 3) :=
  (Finite.injective_iff_surjective).mp (cube_injective_of_not_dvd h)

/-- `3 ∤ #Fˣ` 时，每个 `a : F` 恰有一个立方根。 -/
theorem card_cube_fiber_eq_one (h : ¬ 3 ∣ Fintype.card Fˣ) (a : F) :
    (Finset.univ.filter (fun y : F => y ^ 3 = a)).card = 1 := by
  classical
  obtain ⟨y₀, hy₀⟩ := cube_surjective_of_not_dvd h a
  have hsub : Finset.univ.filter (fun y : F => y ^ 3 = a) = {y₀} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hy
      exact cube_injective_of_not_dvd h (hy.trans hy₀.symm)
    · intro hy
      rw [hy]
      exact hy₀
  rw [hsub, Finset.card_singleton]

/-- **仿射点数**：`3 ∤ #Fˣ` 时 `N_aff(y³ = D(x)) = q`。 -/
theorem NaffK_three_eq_card (h : ¬ 3 ∣ Fintype.card Fˣ) (D : F[X]) :
    NaffK 3 D = Fintype.card F := by
  classical
  unfold NaffK
  have hsplit : (Finset.univ.filter (fun p : F × F => p.2 ^ 3 = D.eval p.1)).card
      = ∑ x : F, (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card := by
    have hcard2 : (Finset.univ.filter (fun p : F × F => p.2 ^ 3 = D.eval p.1)).card =
        ∑ x : F, (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card := by
      refine (Finset.card_eq_sum_ones (s := Finset.univ.filter _)).trans ?_
      rw [Finset.sum_filter]
      have hpr : (∑ a : F × F, (if a.2 ^ 3 = D.eval a.1 then 1 else 0 : ℕ)) =
          ∑ x : F, ∑ y : F, (if y ^ 3 = D.eval x then 1 else 0 : ℕ) := by
        have hu : (Finset.univ : Finset (F × F)) =
            (Finset.univ : Finset F) ×ˢ (Finset.univ : Finset F) := Finset.univ_product_univ
        rw [hu, Finset.sum_product]
      rw [hpr]
      congr 1 with x
      rw [← Finset.sum_filter]
      exact (Finset.card_eq_sum_ones (s :=
        Finset.univ.filter (fun y : F => y ^ 3 = D.eval x))).symm
    exact hcard2
  rw [hsplit]
  trans ∑ _x : F, 1
  · exact Finset.sum_congr rfl (fun x _ => card_cube_fiber_eq_one h (D.eval x))
  · simp

/-- `q ≡ 2 (mod 3)` 时 `3 ∤ #Fˣ`。 -/
theorem not_dvd_card_units_of_card_mod_three_two (hq : Fintype.card F % 3 = 2) :
    ¬ 3 ∣ Fintype.card Fˣ := by
  rw [Fintype.card_units]
  intro h
  have hmod : (Fintype.card F - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  omega

/-- **奇数层**：`q ≡ 2 (mod 3)`、`j` 为奇数时，`N_aff^{(j)} = q^j`
（在 `#K = q^j` 的扩域 `K/F` 上）。 -/
theorem NaffK_three_odd_layer {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {q j : ℕ} (hq : q % 3 = 2) (hj : j % 2 = 1) (hcard : Fintype.card K = q ^ j)
    (D : K[X]) : NaffK 3 D = q ^ j := by
  have hqj : (q ^ j) % 3 = 2 := by
    have hq2 : q ^ 2 % 3 = 1 := by
      rw [pow_two, Nat.mul_mod, hq]
    have hpow2 : ∀ r : ℕ, (q ^ 2) ^ r % 3 = 1 := by
      intro r
      induction r with
      | zero => norm_num
      | succ r ih => rw [pow_succ, Nat.mul_mod, ih, hq2]
    obtain ⟨r, hr⟩ : ∃ r, j = 2 * r + 1 := ⟨j / 2, by omega⟩
    rw [hr, show q ^ (2 * r + 1) = q * (q ^ 2) ^ r by
      rw [pow_add, pow_mul]; ring]
    rw [Nat.mul_mod, hq, hpow2 r]
  rw [← hcard] at hqj
  have hnot := not_dvd_card_units_of_card_mod_three_two hqj
  rw [NaffK_three_eq_card hnot D, hcard]

end Kummer
end FormalDerivativeRiemann
