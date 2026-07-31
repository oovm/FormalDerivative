import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination.Lemmas
import FormalDerivativeParity.Problems.F3CubeRootMod

/-!
# 立方同余的 CRT 合并

设 $L_0,\dots,L_{t-1}\in\mathbb F_3[X]$ 两两互素、首一不可约，$P_i$ 任意。
本模块证明：存在 $H$ 使
$$L_i\mid H^3-P_i\qquad(\forall i<t).$$

归纳构造：已有 $H_0$ 满足前 $t$ 个同余，令 $M=\prod_{i<t}L_i$。取
$aM+bL_t=1$，并对模 $L_t$ 取 $u^3\equiv P_t-H_0^3$ 的立方根 $u$（`exists_cube_sub_dvd_of_irreducible`）。
令 $H=H_0+Ma u$。则 $H\equiv H_0\pmod{L_i}$（$i<t$），且模 $L_t$ 时
$(Ma)^3\equiv1$，故 $H^3\equiv H_0^3+u^3\equiv P_t$。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

/-- **立方同余的有限 CRT**：两两互素的首一不可约模数下，方程组
$H^3\equiv P_i\pmod{L_i}$ 有解。 -/
theorem exists_cubic_crt : ∀ (t : ℕ) (L P : Fin t → (ZMod 3)[X]),
    (∀ i, (L i).Monic) → (∀ i, Irreducible (L i)) →
    (∀ i j, i ≠ j → IsCoprime (L i) (L j)) →
    ∃ H : (ZMod 3)[X], ∀ i, L i ∣ H ^ 3 - P i := by
  intro t
  induction t with
  | zero =>
      intro L P _ _ _
      exact ⟨0, fun i => i.elim0⟩
  | succ t ih =>
      intro L P hmon hirr hcop
      -- 前 t 个模数上的解
      have hmon' : ∀ i : Fin t, (L i.castSucc).Monic := fun i => hmon _
      have hirr' : ∀ i : Fin t, Irreducible (L i.castSucc) := fun i => hirr _
      have hcop' : ∀ i j : Fin t, i ≠ j → IsCoprime (L i.castSucc) (L j.castSucc) := by
        intro i j hij
        exact hcop _ _ fun h => hij (Fin.castSucc_injective t h)
      obtain ⟨H₀, hH₀⟩ := ih (fun i => L i.castSucc) (fun i => P i.castSucc) hmon' hirr' hcop'
      -- 乘积模数
      set M : (ZMod 3)[X] := ∏ i : Fin t, L i.castSucc with hM
      have hcopM : IsCoprime M (L (Fin.last t)) := by
        rw [hM]
        exact IsCoprime.prod_left fun i _ =>
          hcop (i.castSucc) (Fin.last t) (Fin.castSucc_ne_last i)
      obtain ⟨a, b, hab⟩ := hcopM
      -- L_last ∣ a*M - 1
      have hLM : L (Fin.last t) ∣ a * M - 1 := by
        refine ⟨-b, ?_⟩
        linear_combination hab
      -- 模 L_last 的立方根
      obtain ⟨u, hu⟩ := exists_cube_sub_dvd_of_irreducible (hirr (Fin.last t))
        (hmon (Fin.last t)) (p := P (Fin.last t) - H₀ ^ 3)
      refine ⟨H₀ + M * (a * u), ?_⟩
      intro i
      refine Fin.lastCases ?_ ?_ i
      · -- 最后一个模数
        have hcube : (H₀ + M * (a * u)) ^ 3 = H₀ ^ 3 + (M * (a * u)) ^ 3 := by
          rw [add_pow_char]
        have hmain : (H₀ + M * (a * u)) ^ 3 - P (Fin.last t) =
            (H₀ ^ 3 + u ^ 3 - P (Fin.last t)) +
              u ^ 3 * ((a * M) ^ 3 - 1) := by
          rw [hcube, mul_pow, mul_pow]
          ring
        have h1 : L (Fin.last t) ∣ H₀ ^ 3 + u ^ 3 - P (Fin.last t) := by
          have h := hu
          convert h using 1
          ring
        have h2 : L (Fin.last t) ∣ (a * M) ^ 3 - 1 := by
          obtain ⟨c, hc⟩ := hLM
          refine ⟨c * ((a * M) ^ 2 + a * M + 1), ?_⟩
          rw [show (a * M) ^ 3 - 1 = (a * M - 1) * ((a * M) ^ 2 + a * M + 1) from by ring,
            hc]
          ring
        rw [hmain]
        exact dvd_add h1 (dvd_mul_of_dvd_right h2 _)
      · -- 前 t 个模数
        intro j
        have hMj : L j.castSucc ∣ M := by
          rw [hM]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have hdiff : L j.castSucc ∣ (H₀ + M * (a * u)) - H₀ := by
          rw [add_sub_cancel_left]
          exact dvd_mul_of_dvd_left hMj _
        have hcubeDiff : L j.castSucc ∣ (H₀ + M * (a * u)) ^ 3 - H₀ ^ 3 := by
          have hfac : (H₀ + M * (a * u)) ^ 3 - H₀ ^ 3 =
              ((H₀ + M * (a * u)) - H₀) *
                ((H₀ + M * (a * u)) ^ 2 + (H₀ + M * (a * u)) * H₀ + H₀ ^ 2) := by
            ring
          rw [hfac]
          exact dvd_mul_of_dvd_left hdiff _
        have h0 := hH₀ j
        have hsplit : (H₀ + M * (a * u)) ^ 3 - P j.castSucc =
            ((H₀ + M * (a * u)) ^ 3 - H₀ ^ 3) + (H₀ ^ 3 - P j.castSucc) := by
          ring
        rw [hsplit]
        exact dvd_add hcubeDiff h0

end FormalDerivativeParity
