import FormalDerivativeSchanuel.SixExponentials.SixExpLowerBound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 六指数定理：对数形式的下界

第二十九个逻辑块：对第 3.2 步的不等式取对数，得到

`log|δ| ≥ -E0·N·log A - (d-1)·(log N! + E0·N·log(A·B))`，

其中 `d = [E:ℚ]`。这是与第 3.3 步上界比较前的最终下界形式。
-/

open Matrix Finset

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 对数形式的行列式下界。 -/
theorem log_abs_det_lower_bound
    {E : Type*} [Field E] [NumberField E] [Algebra ℚ E]
    (ι : E →ₐ[ℚ] ℂ) {N : ℕ} (A E0 : ℕ)
    {x : Fin 2 → ℝ} {y : Fin 3 → ℝ} {β : Fin 2 → Fin 3 → E}
    (hβ : ∀ i j, ι (β i j) = (A : ℂ) * ((Real.exp (x i * y j) : ℝ) : ℂ))
    (hb : ∀ i j, IsIntegral ℤ (β i j))
    (mf : Fin N → Fin 2 → ℕ) (nf : Fin N → Fin 3 → ℕ)
    (hle : ∀ m n, ∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j ≤ E0)
    (hA : 1 ≤ A) {Ba : ℝ} (hBa : 1 ≤ Ba)
    (hβnorm : ∀ σ : E →ₐ[ℚ] ℂ, σ ≠ ι → ∀ i j, ‖σ (β i j)‖ ≤ (A : ℝ) * Ba)
    (hfreq : Function.Injective (freqOf x mf))
    (hnode : StrictMono (nodeOf y nf))
    (hδne : (expFinMat (freqOf x mf) (nodeOf y nf)).det ≠ 0) :
    -(E0 : ℝ) * (N : ℝ) * Real.log (A : ℝ) -
        (((Module.finrank ℚ E - 1 : ℕ) : ℝ)) *
          (Real.log (Nat.factorial N) + (E0 : ℝ) * (N : ℝ) * Real.log ((A : ℝ) * Ba)) ≤
      Real.log |(expFinMat (freqOf x mf) (nodeOf y nf)).det| := by
  have hmain := det_norm_lower_bound_gamma ι A E0 hβ hb mf nf hle hA hBa hβnorm
    hfreq hnode
  set δ := (expFinMat (freqOf x mf) (nodeOf y nf)).det with hδdef
  set P := (Nat.factorial N : ℝ) * (((A : ℝ) * Ba) ^ E0) ^ N with hPdef
  set d := Module.finrank ℚ E with hddef
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hA)
  have hABpos : (0 : ℝ) < (A : ℝ) * Ba := by positivity
  have hδpos : (0 : ℝ) < |δ| := abs_pos.mpr hδne
  have hfactpos : (0 : ℝ) < (Nat.factorial N : ℝ) := by positivity
  have hPpos : (0 : ℝ) < P := by
    rw [hPdef]
    positivity
  have hpos1 : (0 : ℝ) < (A : ℝ) ^ (E0 * N) := pow_pos hApos _
  have hpos3 : (0 : ℝ) < P ^ (d - 1) := pow_pos hPpos _
  have hlog : 0 ≤ Real.log ((A : ℝ) ^ (E0 * N) * |δ| * P ^ (d - 1)) := by
    have h1 : Real.log 1 ≤ Real.log ((A : ℝ) ^ (E0 * N) * |δ| * P ^ (d - 1)) := by
      apply Real.log_le_log (by norm_num)
      simpa [δ, P, d] using hmain
    simpa using h1
  rw [Real.log_mul (mul_ne_zero (ne_of_gt hpos1) (ne_of_gt hδpos)) (ne_of_gt hpos3),
    Real.log_mul (ne_of_gt hpos1) (ne_of_gt hδpos), Real.log_pow, Real.log_pow] at hlog
  have hlogP : Real.log P =
      Real.log (Nat.factorial N) + (E0 : ℝ) * (N : ℝ) * Real.log ((A : ℝ) * Ba) := by
    rw [hPdef,
      Real.log_mul (ne_of_gt hfactpos)
        (ne_of_gt (pow_pos (pow_pos hABpos E0) N)),
      Real.log_pow, Real.log_pow]
    ring
  rw [hlogP] at hlog
  have hdcast : ((d - 1 : ℕ) : ℝ) = ((Module.finrank ℚ E - 1 : ℕ) : ℝ) := by rw [hddef]
  rw [hdcast] at hlog
  push_cast at hlog ⊢
  linarith

end SixExponentials
end FormalDerivativeSchanuel
