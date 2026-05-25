import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic.Ring

import FormalDerivativeElementary.ArithmeticFunction.LogDerivative

/-!
# 对数导数的素数幂支撑

设 `f` 是归一的乘性算术函数，`g` 是它的 Dirichlet 卷积逆（`f * g = 1`），
`ℓ` 在正输入上可加。则形式对数导数 `∂_ℓ f * g` 只在素数幂处可能非零。

证明分两步：

1. 对互素的 `m, n`，把 `(∂_ℓ f * g) (m * n)` 的除数和分解为关于 `m`、`n` 的两个
   除数和之积，得到
   `(∂_ℓ f * g) (m * n) = (∂_ℓ f * g) m * (f * g) n + (f * g) m * (∂_ℓ f * g) n`；
2. 对 `n` 用素数幂分解归纳：`0` 与 `1` 处为零；素数幂情形按定义成立；互素乘积情形
   由 `f * g = 1` 在两个大于 `1` 的点取零而得到 `0`。

这里只处理形式系数恒等式，不涉及解析收敛。
-/

namespace FormalDerivative

open ArithmeticFunction

/-- 互素乘积的除数和可拆成两个除数和。 -/
theorem sum_divisorsAntidiagonal_mul_coprime {M : Type*} [AddCommMonoid M]
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n) (F : ℕ → ℕ → M) :
    ∑ x ∈ (m * n).divisorsAntidiagonal, F x.1 x.2 =
      ∑ z ∈ m.divisorsAntidiagonal ×ˢ n.divisorsAntidiagonal,
        F (z.1.1 * z.2.1) (z.1.2 * z.2.2) := by
  symm
  refine Finset.sum_nbij'
    (fun z : (ℕ × ℕ) × (ℕ × ℕ) => (z.1.1 * z.2.1, z.1.2 * z.2.2))
    (fun x : ℕ × ℕ => ((x.1.gcd m, x.2.gcd m), (x.1.gcd n, x.2.gcd n)))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hz
    simp only [Finset.mem_product, Nat.mem_divisorsAntidiagonal] at hz ⊢
    obtain ⟨⟨hab, -⟩, ⟨hcd, -⟩⟩ := hz
    refine ⟨?_, Nat.mul_ne_zero hm hn⟩
    rw [show a * c * (b * d) = (a * b) * (c * d) by ring, hab, hcd]
  · rintro ⟨x, y⟩ hz
    simp only [Nat.mem_divisorsAntidiagonal] at hz
    obtain ⟨hxy, -⟩ := hz
    simp only [Finset.mem_product, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hmn hxy, hm⟩,
      ⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hmn.symm (by rw [hxy, mul_comm]), hn⟩⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hz
    simp only [Finset.mem_product, Nat.mem_divisorsAntidiagonal] at hz
    obtain ⟨⟨hab, -⟩, ⟨hcd, -⟩⟩ := hz
    have ha_dvd : a ∣ m := ⟨b, hab.symm⟩
    have hb_dvd : b ∣ m := ⟨a, by rw [mul_comm, hab]⟩
    have hc_dvd : c ∣ n := ⟨d, hcd.symm⟩
    have hd_dvd : d ∣ n := ⟨c, by rw [mul_comm, hcd]⟩
    have han : a.Coprime n := hmn.coprime_dvd_left ha_dvd
    have hbn : b.Coprime n := hmn.coprime_dvd_left hb_dvd
    have hcm : c.Coprime m := (hmn.coprime_dvd_right hc_dvd).symm
    have hdm : d.Coprime m := (hmn.coprime_dvd_right hd_dvd).symm
    simp only [Prod.mk.injEq]
    exact ⟨⟨by simpa [mul_comm] using Nat.gcd_mul_of_coprime_of_dvd hcm ha_dvd,
        by simpa [mul_comm] using Nat.gcd_mul_of_coprime_of_dvd hdm hb_dvd⟩,
      ⟨Nat.gcd_mul_of_coprime_of_dvd han hc_dvd,
        Nat.gcd_mul_of_coprime_of_dvd hbn hd_dvd⟩⟩
  · rintro ⟨x, y⟩ hz
    simp only [Nat.mem_divisorsAntidiagonal] at hz
    obtain ⟨hxy, -⟩ := hz
    simp only [Prod.mk.injEq]
    exact ⟨by rw [← Nat.Coprime.gcd_mul x hmn]; exact Nat.gcd_eq_left (hxy ▸ Nat.dvd_mul_right x y),
      by rw [← Nat.Coprime.gcd_mul y hmn]
         exact Nat.gcd_eq_left (hxy ▸ Nat.dvd_mul_left y x)⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    rfl

/-- 互素乘积上的双线性恒等式：对数导出在 `m * n` 的取值由两端取值与 `f * g` 组合。 -/
theorem convolutionDerivation_mul_apply_mul_coprime {R : Type*} [CommRing R]
    (ℓ : ℕ → R) (hℓ : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b)
    {f g : ArithmeticFunction R} (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n) :
    (convolutionDerivation ℓ f * g) (m * n) =
      (convolutionDerivation ℓ f * g) m * (f * g) n +
        (f * g) m * (convolutionDerivation ℓ f * g) n := by
  simp only [ArithmeticFunction.mul_apply]
  rw [sum_divisorsAntidiagonal_mul_coprime hm hn hmn
    (fun x y => (convolutionDerivation ℓ f) x * g y)]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product',
    ← Finset.sum_product', ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hz
  simp only [Finset.mem_product, Nat.mem_divisorsAntidiagonal] at hz
  obtain ⟨⟨hab, -⟩, ⟨hcd, -⟩⟩ := hz
  have ha_dvd : a ∣ m := ⟨b, hab.symm⟩
  have hb_dvd : b ∣ m := ⟨a, by rw [mul_comm, hab]⟩
  have hc_dvd : c ∣ n := ⟨d, hcd.symm⟩
  have hd_dvd : d ∣ n := ⟨c, by rw [mul_comm, hcd]⟩
  have hac : a.Coprime c := (hmn.coprime_dvd_left ha_dvd).coprime_dvd_right hc_dvd
  have hbd : b.Coprime d := (hmn.coprime_dvd_left hb_dvd).coprime_dvd_right hd_dvd
  have ha0 : a ≠ 0 := by rintro rfl; exact hm (by rw [← hab, zero_mul])
  have hc0 : c ≠ 0 := by rintro rfl; exact hn (by rw [← hcd, zero_mul])
  have hl : ℓ (a * c) = ℓ a + ℓ c := hℓ a c ha0 hc0
  have hf' : f (a * c) = f a * f c := hf.map_mul_of_coprime hac
  have hg' : g (b * d) = g b * g d := hg.map_mul_of_coprime hbd
  simp only [convolutionDerivation, pointwiseMul_apply]
  rw [hl, hf', hg']
  ring

/-- 非素数幂处，形式对数导数为零。 -/
theorem logDerivative_eq_zero_of_not_isPrimePow {R : Type*} [CommRing R]
    (ℓ : ℕ → R) (hℓ1 : ℓ 1 = 0)
    (hℓmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b)
    {f g : ArithmeticFunction R} (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (hfg : f * g = 1) {n : ℕ} (hn : ¬ IsPrimePow n) :
    logDerivative ℓ f g n = 0 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero =>
      exact map_zero
  | prime_pow p k hp =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using logDerivative_apply_one ℓ hℓ1 f g
      · exact absurd ⟨p, k, Nat.prime_iff.mp hp, hk, rfl⟩ hn
  | coprime a b ha hb hab _ _ =>
      show (convolutionDerivation ℓ f * g) (a * b) = 0
      rw [convolutionDerivation_mul_apply_mul_coprime ℓ hℓmul hf hg
        (by omega) (by omega) hab, hfg]
      simp [ha.ne', hb.ne']

/-- 形式对数导数非零处必为素数幂。 -/
theorem isPrimePow_of_logDerivative_ne_zero {R : Type*} [CommRing R]
    (ℓ : ℕ → R) (hℓ1 : ℓ 1 = 0)
    (hℓmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b)
    {f g : ArithmeticFunction R} (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (hfg : f * g = 1) {n : ℕ} (hn : logDerivative ℓ f g n ≠ 0) :
    IsPrimePow n := by
  by_contra h
  exact hn (logDerivative_eq_zero_of_not_isPrimePow ℓ hℓ1 hℓmul hf hg hfg h)

/-- 一般支撑定理在 `f = ζ`、`g = μ` 上的实例。 -/
theorem logDerivative_zeta_moebius_isPrimePow {R : Type*} [CommRing R]
    (ℓ : ℕ → R) (hℓ1 : ℓ 1 = 0)
    (hℓmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b)
    {n : ℕ}
    (hn : logDerivative ℓ (ArithmeticFunction.zeta : ArithmeticFunction R)
      (ArithmeticFunction.moebius : ArithmeticFunction R) n ≠ 0) :
    IsPrimePow n :=
  isPrimePow_of_logDerivative_ne_zero ℓ hℓ1 hℓmul
    ArithmeticFunction.isMultiplicative_zeta.natCast
    ArithmeticFunction.isMultiplicative_moebius.intCast
    ArithmeticFunction.coe_zeta_mul_coe_moebius hn

end FormalDerivative
