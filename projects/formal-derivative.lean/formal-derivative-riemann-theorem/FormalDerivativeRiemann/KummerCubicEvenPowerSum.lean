import FormalDerivativeRiemann.KummerCubicEvenLayer
import FormalDerivativeRiemann.KummerPowerSumBound
import FormalDerivativeRiemann.KummerAQVanishingGen
import FormalDerivativeRiemann.KummerCubicBaseChangeGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 非分裂底域的偶数层 Newton 幂和（逻辑块 S49）

在 `K₂ = F_{q²}` 上，S38 的消失性 `A_n=0 (n≥d)` 与 Newton 恒等式给出

`BQ_ψ(r) = −Σ_{β∈roots ψ} β^r`。

代入 S45 的偶数层点数公式，得底域第 `2r` 层的“逆根幂和”读数：

`N_aff^{(2r)} − q^{2r} = −Σ_{ψ≠1} Σ_{β∈roots ψ} β^r`。

若底域逆根为 `α_i`，左边应由 `−Σ_i α_i^{2r}` 给出；
因此本式正是后续用 `eq_of_mul_P_eq` 证明
`∏_i(1−α_i²u) = ∏_ψ L_{ψ,K₂}(u)` 的幂和输入。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- `F_{q²}` 上每个非平凡三次特征的 Euler 系数消失（`n≥d`）。 -/
theorem AQ_vanishing_three_square {D : F[X]} {d : ℕ}
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd1 : 1 ≤ d) (hdmod : d % 3 ≠ 0)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra F K] [CharP K p]
    {ψ : Xm K 3} (hψ1 : ψ.1 ≠ 1) :
    ∀ n : ℕ, d ≤ n → AQ (kummerRes ψ.1 (D.map (algebraMap F K))) n = 0 := by
  have hψ3 : ψ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using ψ.2
  have hDK : (D.map (algebraMap F K)).Monic := hD.map (algebraMap F K)
  have hDKdeg : (D.map (algebraMap F K)).natDegree = d := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap F K) (by
      rw [Polynomial.Monic.leadingCoeff hD]
      simp)]
    exact hdeg
  have hlt : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
  by_cases h1 : d % 3 = 1
  · intro n hn
    exact AQ_eq_zero_of_monic_of_mod hψ1 hψ3 hDK hDKdeg hd1 h1 hn
  · have h2 : d % 3 = 2 := by omega
    intro n hn
    exact AQ_eq_zero_of_monic_of_mod_sq hψ1 hψ3 hDK hDKdeg hd1 h2 hn

/-- **偶数层幂和公式**：`q≡2 mod3`、`r≥1` 时，底域第 `2r` 层误差等于
`F_{q²}` 上两个非平凡特征逆根的第 `r` 个幂和的负数。 -/
theorem even_layer_eq_neg_sum_pow_roots {D : F[X]} {d : ℕ}
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hq : Fintype.card F % 3 = 2) (r : ℕ) [NeZero r] :
    (NaffK (F := FiniteField.Extension F p (2 * r)) 3
        (D.map (algebraMap F (FiniteField.Extension F p (2 * r)))) : ℂ)
      - ((Fintype.card F : ℂ) ^ (2 * r))
      = - ∑ ψ ∈ (Finset.univ : Finset (Xm (FiniteField.Extension F p 2) 3)).erase
          (oneXm (FiniteField.Extension F p 2) 3),
          ∑ β : Fin (RpolyK ψ (D.map (algebraMap F (FiniteField.Extension F p 2))) d).roots.toList.length,
            (alphaFamK ψ (D.map (algebraMap F (FiniteField.Extension F p 2))) d β) ^ r := by
  classical
  let K2 := FiniteField.Extension F p 2
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hDpos : 0 < (D.map (algebraMap F K2)).natDegree := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap F K2) (by
      rw [Polynomial.Monic.leadingCoeff hD]
      simp), hdeg]
    omega
  have hlayer := NaffK_three_even_layer (p := p) hq r D
  rw [hlayer]
  have hsum : ∀ ψ ∈ (Finset.univ : Finset (Xm K2 3)).erase (oneXm K2 3),
      BQ (kummerRes ψ.1 (D.map (algebraMap F K2))) r
        = - ∑ β : Fin (RpolyK ψ (D.map (algebraMap F K2)) d).roots.toList.length,
            (alphaFamK ψ (D.map (algebraMap F K2)) d β) ^ r := by
    intro ψ hψ
    rw [Finset.mem_erase] at hψ
    have hψ1 : ψ.1 ≠ 1 := fun h1 => hψ.1 (Subtype.ext h1)
    have hvan := AQ_vanishing_three_square (p := p) hD hdeg (by omega) hdmod hψ1
    have hnewton := sum_pow_alphaFamK ψ (D.map (algebraMap F K2)) (r := d) (j := r - 1)
    have hroots := sum_pow_roots_K ψ (D.map (algebraMap F K2)) hDpos
      (r := d) (by omega) hvan (r - 1)
    have hrr : r - 1 + 1 = r := by omega
    rw [hrr] at hnewton hroots
    rw [hnewton, hroots, neg_neg]
  rw [Finset.sum_congr rfl hsum, Finset.sum_neg_distrib]

end Kummer
end FormalDerivativeRiemann
