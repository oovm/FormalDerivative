import Mathlib.Analysis.Real.Sqrt
import FormalDerivativeCollatz.CoupledDelay

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Topology
noncomputable section

def scale (d : ℕ) := (99/100 : ℝ)^d
def size (d : ℕ) (e : ℤ) := Real.sqrt ((e.natAbs : ℝ) / 3^d)
def weight (s : Gap) := scale s.1 * size s.1 s.2

theorem scale_pos (d : ℕ) : 0 < scale d := by unfold scale; positivity
theorem scale_succ (d : ℕ) : scale (d+1) = scale d * (99/100) := pow_succ _ _
theorem size_nonneg (d : ℕ) (e : ℤ) : 0 ≤ size d e := Real.sqrt_nonneg _
theorem size_sq (d : ℕ) (e : ℤ) : size d e ^ 2 * 3^d = (e.natAbs : ℝ) := by
  rw [size,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]

private theorem shrink {d : ℕ} {e f : ℤ} (h : 2*f.natAbs ≤ e.natAbs) :
    size d f ≤ 71/100 * size d e + 1 := by
  have hb : 2*(f.natAbs:ℝ) ≤ e.natAbs := by exact_mod_cast h
  rw [← size_sq d f, ← size_sq d e, ← mul_assoc] at hb
  have hh := le_of_mul_le_mul_right hb (by positivity : (0:ℝ) < 3^d)
  apply (sq_le_sq₀ (size_nonneg _ _) (by have := size_nonneg d e; positivity)).mp
  nlinarith only [hh,size_nonneg d e,sq_nonneg (size d e)]

private theorem grow {d : ℕ} {e f : ℤ} (h : 2*f.natAbs ≤ 3*e.natAbs + 3^d) :
    size d f ≤ 123/100 * size d e + 1 := by
  have hb : 2*(f.natAbs:ℝ) ≤ 3*e.natAbs + (3:ℝ)^d := by exact_mod_cast h
  rw [← size_sq d f, ← size_sq d e, ← mul_assoc, ← mul_assoc, ← add_one_mul] at hb
  have hh := le_of_mul_le_mul_right hb (by positivity : (0:ℝ) < 3^d)
  apply (sq_le_sq₀ (size_nonneg _ _) (by have := size_nonneg d e; positivity)).mp
  nlinarith only [hh,size_nonneg d e,sq_nonneg (size d e)]

private theorem up {d : ℕ} {e f : ℤ} (h : 2*f.natAbs ≤ 3*e.natAbs + 1) :
    size (d+1) f ≤ 71/100 * size d e + 1 := by
  have hb : 2*(f.natAbs:ℝ) ≤ 3*e.natAbs + 1 := by exact_mod_cast h
  have hh : 2*size (d+1) f^2*3 ≤ 3*size d e^2 + 1 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 3^d)
    rw [← size_sq (d+1) f, ← size_sq d e,pow_succ (3:ℝ) d] at hb
    linarith only [hb,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := d)]
  apply (sq_le_sq₀ (size_nonneg _ _) (by have := size_nonneg d e; positivity)).mp
  nlinarith only [hh,size_nonneg d e,sq_nonneg (size d e)]

private theorem down {d : ℕ} {e f : ℤ} (h : 2*f.natAbs ≤ e.natAbs + 3^d) :
    size d f ≤ 123/100 * size (d+1) e + 1 := by
  have hb : 2*(f.natAbs:ℝ) ≤ e.natAbs + (3:ℝ)^d := by exact_mod_cast h
  have hh : 2*size d f^2 ≤ 3*size (d+1) e^2 + 1 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 3^d)
    rw [← size_sq d f, ← size_sq (d+1) e,pow_succ (3:ℝ) d] at hb
    linarith only [hb]
  apply (sq_le_sq₀ (size_nonneg _ _) (by have := size_nonneg (d+1) e; positivity)).mp
  nlinarith only [hh,size_nonneg (d+1) e,sq_nonneg (size (d+1) e)]

theorem weight_drift (s : Gap) :
    weight (left s) + weight (right s) ≤ 49/25*weight s + 4*scale s.1 := by
  obtain ⟨d,e⟩ := s
  have ho : (3:ℤ)^d % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp ((by decide : Odd 3).pow (n := d))
  have hp : ((3:ℕ)^d:ℤ) = (3:ℤ)^d := by push_cast; rfl
  have ht : 0 < (3:ℤ)^d := by positivity
  by_cases he : e%2 = 0
  · simp only [weight, left, right, he, ite_true]
    have h₁ := shrink (d := d) (e := e) (f := e/2) (by omega)
    have h₂ := grow (d := d) (e := e) (f := (3*e+1-3^d)/2) (by omega)
    rw [← mul_add, mul_left_comm (49/25:ℝ), mul_comm (4:ℝ), ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂,size_nonneg d e]) (scale_pos _).le
  have h₁ := up (d := d) (e := e) (f := (3*e+1)/2) (by omega)
  cases d with
  | zero =>
    have h₂ := up (d := 0) (e := e) (f := (1-3*e)/2) (by omega)
    simp only [weight, left, right, he, ite_false, scale, pow_zero, pow_one]
    linarith only [h₁,h₂,size_nonneg 0 e]
  | succ d =>
    have hp' : ((3:ℕ)^d:ℤ) = (3:ℤ)^d := by push_cast; rfl
    have ht' : 0 < (3:ℤ)^d := by positivity
    have h₂ := down (d := d) (e := e) (f := (e-3^d)/2) (by omega)
    simp only [weight,left,right,he,ite_false,scale_succ]
    linarith only [mul_le_mul_of_nonneg_left h₁ (scale_pos d).le,
      mul_le_mul_of_nonneg_left h₂ (scale_pos d).le,
      mul_nonneg (scale_pos d).le (size_nonneg (d+1) e),scale_pos d]

end

end FormalDerivativeCollatz.Coupling
