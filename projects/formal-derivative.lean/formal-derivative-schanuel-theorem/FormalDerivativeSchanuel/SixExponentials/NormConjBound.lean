import FormalDerivativeSchanuel.SixExponentials.NormIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Norm.Transitivity

/-!
# 六指数定理：共轭上界与范数下界

第八个逻辑块：把共轭上界乘入范数。

固定数域 \(E\) 与嵌入 \(\iota:E\to\mathbb C\)。若 \(\Delta\ne0\) 是代数整数，
且所有其他共轭满足 \(\|\sigma(\Delta)\|\le C\)，则

\[
1\le \|\iota(\Delta)\|\,C^{[E:\mathbb Q]-1}.
\]

这是纸面证明第 3.2 步的核心算术估计。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 共轭上界推出指定嵌入下的范数下界。 -/
theorem norm_conj_bound
    {E : Type*} [Field E] [NumberField E] [Algebra ℚ E]
    (ι : E →ₐ[ℚ] ℂ) (Δ : E) (hΔ : Δ ≠ 0) (hint : IsIntegral ℤ Δ)
    {C : ℝ}
    (hC : ∀ σ : E →ₐ[ℚ] ℂ, σ ≠ ι → ‖σ Δ‖ ≤ C) :
    (1 : ℝ) ≤ ‖ι Δ‖ * C ^ (Module.finrank ℚ E - 1) := by
  classical
  have hnorm := Algebra.norm_eq_prod_embeddings (K := ℚ) (L := E) (E := ℂ) Δ
  have hnorm_abs : ‖algebraMap ℚ ℂ (Algebra.norm ℚ Δ)‖ =
      ∏ σ : E →ₐ[ℚ] ℂ, ‖σ Δ‖ := by
    rw [hnorm, norm_prod]
  have hge : (1 : ℝ) ≤ ∏ σ : E →ₐ[ℚ] ℂ, ‖σ Δ‖ := by
    rw [← hnorm_abs]
    exact one_le_abs_norm_of_isIntegral Δ hΔ hint
  let s := Finset.univ.erase ι
  have hsplit : (∏ σ : E →ₐ[ℚ] ℂ, ‖σ Δ‖) =
      ‖ι Δ‖ * ∏ σ ∈ s, ‖σ Δ‖ := by
    rw [← Finset.prod_erase_mul (Finset.univ) (fun σ => ‖σ Δ‖)
      (Finset.mem_univ ι)]
    ring
  have hprod_le : (∏ σ ∈ s, ‖σ Δ‖) ≤ C ^ s.card := by
    calc
      (∏ σ ∈ s, ‖σ Δ‖) ≤ ∏ σ ∈ s, C := by
        refine Finset.prod_le_prod₀ (fun σ _ => norm_nonneg _) ?_
        intro σ hσ
        exact hC σ (Finset.mem_erase.mp hσ).1
      _ = C ^ s.card := by rw [Finset.prod_const]
  have hcard : s.card = Module.finrank ℚ E - 1 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem (Finset.mem_univ ι), Finset.card_univ,
      AlgHom.card (F := ℚ) (E := E) (K := ℂ)]
  have hle : (∏ σ ∈ s, ‖σ Δ‖) ≤ C ^ (Module.finrank ℚ E - 1) := by
    simpa [hcard] using hprod_le
  have hnonneg : 0 ≤ ‖ι Δ‖ := norm_nonneg _
  have h1 : (1 : ℝ) ≤ (∏ σ ∈ s, ‖σ Δ‖) * ‖ι Δ‖ := by
    simpa [hsplit, mul_comm] using hge
  calc
    (1 : ℝ) ≤ (∏ σ ∈ s, ‖σ Δ‖) * ‖ι Δ‖ := h1
    _ ≤ C ^ (Module.finrank ℚ E - 1) * ‖ι Δ‖ :=
      mul_le_mul_of_nonneg_right hle hnonneg
    _ = ‖ι Δ‖ * C ^ (Module.finrank ℚ E - 1) := by ring

end SixExponentials
end FormalDerivativeSchanuel
