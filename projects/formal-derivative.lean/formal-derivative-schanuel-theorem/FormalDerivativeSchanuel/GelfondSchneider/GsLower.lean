import FormalDerivativeSchanuel.GelfondSchneider.GsMatrix
import FormalDerivativeSchanuel.SixExponentials.DetNormLower

/-!
# Gelfond–Schneider：算术下界（数据级）

第四个逻辑块（b）：反设 `γ = a^b` 代数后，GS 矩阵元 `(m+nb)^j a^{ms} γ^{ns}`
留在数域 `E = ℚ(a, b, γ)` 内。给定统一清分母 `A`（每元 `A • entry` 代数整数）
与共轭元素上界 `Bc`，复用六指数线的 `det_norm_lower_bound`：

\[
1\leqslant \lVert\iota(\det)\rVert\cdot\bigl(N!\,Bc^{N}\bigr)^{d-1},
\qquad N=K\cdot R,\ d=[E:\mathbb{Q}].
\]

因 \(\iota(\det)=A^{N}\cdot(\delta:\mathbb{C})\)，取对数得

\[
\log|\delta|\geqslant -N\log A-(d-1)\bigl(\log N!+N\log Bc\bigr).
\]
-/

namespace FormalDerivativeSchanuel
namespace GelfondSchneider

open Matrix SixExponentials

/-- 全体乘以 `A` 后的 GS 数域矩阵。 -/
noncomputable def gsMatA {E : Type*} [Field E] [Algebra ℚ E]
    (A : ℕ) (a b γ : E) (D K R : ℕ) (e : Fin (K * R) ≃ Fin D × Fin D) :
    Matrix (Fin (K * R)) (Fin (K * R)) E :=
  fun i j => (A : E) * gsEntryE a b γ D K R e i j

/-- 清分母矩阵的行列式等于 `A^N` 乘原行列式。 -/
theorem det_gsMatA {E : Type*} [Field E] [Algebra ℚ E]
    (A : ℕ) (a b γ : E) (D K R : ℕ) (e : Fin (K * R) ≃ Fin D × Fin D) :
    (gsMatA A a b γ D K R e).det =
      (A : E) ^ (K * R) * (gsMatE a b γ D K R e).det := by
  classical
  have hcard : Fintype.card (Fin (K * R)) = K * R := Fintype.card_fin (K * R)
  calc (gsMatA A a b γ D K R e).det
      = ((A : E) • (gsMatE a b γ D K R e)).det := by
          congr 1
    _ = (A : E) ^ Fintype.card (Fin (K * R)) *
        (gsMatE a b γ D K R e).det := Matrix.det_smul _ _
    _ = (A : E) ^ (K * R) * (gsMatE a b γ D K R e).det := by
        rw [hcard]

/-- **算术下界**（数据级）。 -/
theorem gs_log_lower {E : Type*} [Field E] [NumberField E] [Algebra ℚ E]
    (ι : E →ₐ[ℚ] ℂ) (A : ℕ) (Bc : ℝ) (hA : 1 ≤ A) (hBc : 1 ≤ Bc)
    (a b γ : E) (ar br γr : ℝ)
    (ha : ι a = (ar : ℂ)) (hb : ι b = (br : ℂ)) (hg : ι γ = (γr : ℂ))
    (har0 : 0 < ar) (har1 : ar ≠ 1) (hbr : Irrational br)
    (hγr : γr = Real.exp (br * Real.log ar))
    (D K R : ℕ) (e : Fin (K * R) ≃ Fin D × Fin D)
    (hAint : ∀ i j, IsIntegral ℤ ((A : E) * gsEntryE a b γ D K R e i j))
    (hBnd : ∀ σ : E →ₐ[ℚ] ℂ, σ ≠ ι → ∀ i j,
      ‖(A : ℂ) * σ (gsEntryE a b γ D K R e i j)‖ ≤ Bc) :
    -(↑(K * R) * Real.log (A : ℝ) +
        ↑(Module.finrank ℚ E - 1) *
          (Real.log (Nat.factorial (K * R)) + ↑(K * R) * Real.log Bc)) ≤
      Real.log |gsDelta ar br D K R e| := by
  classical
  have hδne : gsDelta ar br D K R e ≠ 0 := gsDelta_ne_zero har0 har1 hbr D K R e
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (by omega : (0 : ℕ) < A)
  have hdEne : (gsMatE a b γ D K R e).det ≠ 0 := by
    intro h
    have h' : ((gsDelta ar br D K R e : ℝ) : ℂ) = 0 := by
      rw [gsDelta_eq_map_det ι ha hb hg har0 hγr D K R e, h, map_zero]
    exact hδne (by simpa using h')
  have hdetne : (gsMatA A a b γ D K R e).det ≠ 0 := by
    rw [det_gsMatA]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega : A ≠ 0))) hdEne
  have hconj : ∀ σ : E →ₐ[ℚ] ℂ, σ ≠ ι → ∀ i j,
      ‖σ ((A : E) * gsEntryE a b γ D K R e i j)‖ ≤ Bc := by
    intro σ hσ i j
    rw [map_mul, map_natCast]
    exact hBnd σ hσ i j
  have h3 : (1 : ℝ) ≤ ‖ι ((gsMatA A a b γ D K R e).det)‖ *
      (Nat.factorial (K * R) * Bc ^ (K * R)) ^ (Module.finrank ℚ E - 1) := by
    have h := det_norm_lower_bound ι (fun i j => (A : E) * gsEntryE a b γ D K R e i j)
      hAint hdetne hconj
    have hmat : Matrix.of (fun i j => (A : E) * gsEntryE a b γ D K R e i j) =
        gsMatA A a b γ D K R e := rfl
    rw [hmat] at h
    convert h using 1
    · simp [Fintype.card_fin]
  have h2 : ‖ι ((gsMatA A a b γ D K R e).det)‖ =
      (A : ℝ) ^ (K * R) * |gsDelta ar br D K R e| := by
    rw [det_gsMatA, map_mul, map_pow, map_natCast]
    rw [← gsDelta_eq_map_det ι ha hb hg har0 hγr D K R e]
    rw [norm_mul, norm_pow, norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  have h3' : (1 : ℝ) ≤ (A : ℝ) ^ (K * R) * |gsDelta ar br D K R e| *
      (Nat.factorial (K * R) * Bc ^ (K * R)) ^ (Module.finrank ℚ E - 1) := by
    rw [← h2]
    exact h3
  have hpos1 : 0 < (A : ℝ) ^ (K * R) * |gsDelta ar br D K R e| :=
    mul_pos (pow_pos hA0 _) (abs_pos.mpr hδne)
  have hpos2 : 0 < (Nat.factorial (K * R) * Bc ^ (K * R)) ^
      (Module.finrank ℚ E - 1) := by
    refine pow_pos (mul_pos ?_ ?_) _
    · exact_mod_cast Nat.factorial_pos _
    · have : (0 : ℝ) < Bc := by linarith
      exact pow_pos this _
  have h4 : 0 ≤ Real.log ((A : ℝ) ^ (K * R) * |gsDelta ar br D K R e|) +
      Real.log ((Nat.factorial (K * R) * Bc ^ (K * R)) ^
        (Module.finrank ℚ E - 1)) := by
    have h5 : Real.log ((A : ℝ) ^ (K * R) * |gsDelta ar br D K R e| *
        (Nat.factorial (K * R) * Bc ^ (K * R)) ^ (Module.finrank ℚ E - 1)) =
        Real.log ((A : ℝ) ^ (K * R) * |gsDelta ar br D K R e|) +
        Real.log ((Nat.factorial (K * R) * Bc ^ (K * R)) ^
          (Module.finrank ℚ E - 1)) :=
      Real.log_mul (ne_of_gt hpos1) (ne_of_gt hpos2)
    have h6 : 0 ≤ Real.log ((A : ℝ) ^ (K * R) * |gsDelta ar br D K R e| *
        (Nat.factorial (K * R) * Bc ^ (K * R)) ^ (Module.finrank ℚ E - 1)) :=
      Real.log_nonneg h3'
    linarith
  have h7 : Real.log ((A : ℝ) ^ (K * R) * |gsDelta ar br D K R e|) =
      ↑(K * R) * Real.log (A : ℝ) + Real.log |gsDelta ar br D K R e| := by
    rw [Real.log_mul (ne_of_gt (pow_pos hA0 _)) (abs_pos.mpr hδne).ne',
      Real.log_pow]
  have h8 : Real.log ((Nat.factorial (K * R) * Bc ^ (K * R)) ^
      (Module.finrank ℚ E - 1)) =
      ↑(Module.finrank ℚ E - 1) *
        (Real.log (Nat.factorial (K * R)) + ↑(K * R) * Real.log Bc) := by
    have hp : (0 : ℝ) < Nat.factorial (K * R) := by exact_mod_cast Nat.factorial_pos _
    have hq : (0 : ℝ) < Bc ^ (K * R) := pow_pos (by linarith) _
    rw [Real.log_pow, Real.log_mul (ne_of_gt hp) (ne_of_gt hq),
      Real.log_pow]
  have h9 : 0 ≤ ↑(K * R) * Real.log (A : ℝ) +
      Real.log |gsDelta ar br D K R e| +
      ↑(Module.finrank ℚ E - 1) *
        (Real.log (Nat.factorial (K * R)) + ↑(K * R) * Real.log Bc) := by
    rw [← h7, ← h8]
    exact h4
  linarith

end GelfondSchneider
end FormalDerivativeSchanuel
