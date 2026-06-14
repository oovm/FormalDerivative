import FormalDerivativeRiemann.KummerPointCount

set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 与单位群阶互素的指数幂映射（逻辑块 S59）

若 `Nat.Coprime m #Fˣ`，则 `Fˣ` 上没有非平凡的 `m` 次单位根，
`y↦y^m` 在整个 `F` 上是双射。于是任意 `D` 的每条竖线恰有一个点，

`NaffK m D = #F`。

这是 S43 三次情形在任意 `m` 上的正确推广；对复合 `m`，条件应写成互素，
不能仅写 `¬ m ∣ #Fˣ`（例如 `m=4` 而 `#Fˣ=6` 时仍可能有二阶元）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `gcd(m,#Fˣ)=1` 时唯一的 `m` 次单位根是 `1`。 -/
theorem pow_unit_eq_one_of_coprime {m : ℕ} (hco : Nat.Coprime m (Fintype.card Fˣ))
    {w : Fˣ} (hw : w ^ m = 1) : w = 1 := by
  have hordm : orderOf w ∣ m := orderOf_dvd_of_pow_eq_one hw
  have hordc : orderOf w ∣ Fintype.card Fˣ := orderOf_dvd_card (G := Fˣ)
  have hg : orderOf w ∣ Nat.gcd m (Fintype.card Fˣ) := Nat.dvd_gcd hordm hordc
  rw [hco.gcd_eq_one] at hg
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hg)

/-- 互素条件下 `y↦y^m` 在 `F` 上 injective（要求 `0<m`）。 -/
theorem pow_injective_of_coprime {m : ℕ} (hm : 0 < m)
    (hco : Nat.Coprime m (Fintype.card Fˣ)) : Function.Injective (fun y : F => y ^ m) := by
  intro y z hyz
  by_cases hy : y = 0
  · subst y
    have hz0 : z ^ m = 0 := by simpa [zero_pow hm.ne'] using hyz.symm
    exact (eq_zero_of_pow_eq_zero hz0).symm
  · by_cases hz : z = 0
    · subst z
      have hy0 : y ^ m = 0 := by simpa [zero_pow hm.ne'] using hyz
      exact absurd (eq_zero_of_pow_eq_zero hy0) hy
    · let u : Fˣ := Units.mk0 y hy
      let v : Fˣ := Units.mk0 z hz
      have huv : u ^ m = v ^ m := by
        apply Units.ext
        simpa [u, v] using hyz
      have hq : (u * v⁻¹) ^ m = 1 := by
        rw [mul_pow, inv_pow, huv, mul_inv_cancel (v ^ m)]
      have h1 := pow_unit_eq_one_of_coprime hco hq
      have huv' : u = v := by
        have := congrArg (fun w : Fˣ => w * v) h1
        simpa using this
      exact congrArg (fun w : Fˣ => (w : F)) huv'

/-- 互素条件下幂映射 surjective。 -/
theorem pow_surjective_of_coprime {m : ℕ} (hm : 0 < m)
    (hco : Nat.Coprime m (Fintype.card Fˣ)) : Function.Surjective (fun y : F => y ^ m) :=
  (Finite.injective_iff_surjective).mp (pow_injective_of_coprime hm hco)

/-- 每个 `a : F` 恰有一个 `m` 次根。 -/
theorem card_pow_fiber_eq_one {m : ℕ} (hm : 0 < m)
    (hco : Nat.Coprime m (Fintype.card Fˣ)) (a : F) :
    (Finset.univ.filter (fun y : F => y ^ m = a)).card = 1 := by
  classical
  obtain ⟨y₀, hy₀⟩ := pow_surjective_of_coprime hm hco a
  have hsub : Finset.univ.filter (fun y : F => y ^ m = a) = {y₀} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hy
      exact pow_injective_of_coprime hm hco (hy.trans hy₀.symm)
    · intro hy
      rw [hy]
      exact hy₀
  rw [hsub, Finset.card_singleton]

/-- **一般仿射点数**：`gcd(m,#Fˣ)=1` 时 `NaffK m D=#F`。 -/
theorem NaffK_m_eq_card_of_coprime {m : ℕ} (hm : 0 < m)
    (hco : Nat.Coprime m (Fintype.card Fˣ)) (D : F[X]) :
    NaffK m D = Fintype.card F := by
  classical
  unfold NaffK
  have hsplit : (Finset.univ.filter (fun p : F × F => p.2 ^ m = D.eval p.1)).card
      = ∑ x : F, (Finset.univ.filter (fun y : F => y ^ m = D.eval x)).card := by
    refine (Finset.card_eq_sum_ones (s := Finset.univ.filter _)).trans ?_
    rw [Finset.sum_filter]
    have hpr : (∑ a : F × F, (if a.2 ^ m = D.eval a.1 then 1 else 0 : ℕ))
        = ∑ x : F, ∑ y : F, (if y ^ m = D.eval x then 1 else 0 : ℕ) := by
      have hu : (Finset.univ : Finset (F × F)) =
          (Finset.univ : Finset F) ×ˢ (Finset.univ : Finset F) := Finset.univ_product_univ
      rw [hu, Finset.sum_product]
    rw [hpr]
    congr 1 with x
    rw [← Finset.sum_filter]
    exact (Finset.card_eq_sum_ones (s :=
      Finset.univ.filter (fun y : F => y ^ m = D.eval x))).symm
  rw [hsplit]
  trans ∑ _x : F, 1
  · exact Finset.sum_congr rfl (fun x _ => card_pow_fiber_eq_one hm hco (D.eval x))
  · simp

end Kummer
end FormalDerivativeRiemann
