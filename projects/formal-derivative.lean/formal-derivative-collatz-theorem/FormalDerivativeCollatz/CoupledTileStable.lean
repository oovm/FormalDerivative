import FormalDerivativeCollatz.CoupledTileHigh
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Compare an unscaled column with the basis after accounting for the
    actual sizes of the atoms. The determinant test is the one-column
    exchange inequality for a maximal normalized minor. -/
theorem tile_minor_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (c U : Fin n → ℝ) (A : ℝ) (hd : M.det ≠ 0)
    (hmax : ∀ i, |(M.updateCol i (fun j => ∑ k, c k • M j k)).det| * |U i| ≤
      |M.det| * |A|) :
    ∀ i, |c i * U i| ≤ |A| := by
  intro i
  have he := hmax i
  rw [Matrix.det_updateCol_sum,smul_eq_mul,abs_mul,mul_comm |c i|,mul_assoc,
    ← abs_mul] at he
  exact le_of_mul_le_mul_left he (abs_pos.mpr hd)

/-- A short block contributes at its left endpoint. A phase at either
    endpoint satisfies the same estimate with the corresponding tail. -/
theorem tile_tail_transport {x a l : ℕ} {R : ℝ} {F : ℝ}
    (h : R * |F| ≤ (shortcut^[a] x : ℝ)) :
    R * |(2:ℝ)^a * 3^oddSteps l (shortcut^[a] x) * F| ≤
      2^(a+l) * (shortcut^[a+l] x : ℝ) := by
  have ht : (3:ℝ)^oddSteps l (shortcut^[a] x) * (shortcut^[a] x : ℝ) ≤
      2^l * (shortcut^[l] (shortcut^[a] x) : ℝ) := by
    exact_mod_cast (show 3^oddSteps l (shortcut^[a] x) * shortcut^[a] x ≤
      2^l * shortcut^[l] (shortcut^[a] x) by
      rw [fine_affine]; exact Nat.le_add_right _ _)
  rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2^a * 3^oddSteps l (shortcut^[a] x) by positivity),
    pow_add,add_comm a l,iterate_add_apply]
  calc
    _ = (2:ℝ)^a * 3^oddSteps l (shortcut^[a] x) * (R * |F|) := by ring
    _ ≤ (2:ℝ)^a * 3^oddSteps l (shortcut^[a] x) * (shortcut^[a] x : ℝ) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_left ht (by positivity)

/-- Discard whole zero groups. Even a partial selection of the remaining
    atom expansions cannot recover the endpoint when every selected piece
    is small relative to its own transported source. -/
theorem tile_no_small_reconstruction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (piece source : ι → ℝ) (S : Finset ι) {Z R E : ℝ}
    (hz : Z ≠ 0) (hr : 0 < R) (he : 0 ≤ E)
    (hfull : ∑ i, piece i = Z) (hzero : ∑ i ∈ Sᶜ, piece i = 0)
    (hs : ∀ i ∈ S, R * |source i| ≤ |Z|)
    (hp : ∀ i ∈ S, |piece i| ≤ E * |source i|) :
    R ≤ S.card * E := by
  classical
  have hsum : ∑ i ∈ S, piece i = Z := by
    simpa only [hzero,add_zero,hfull] using sum_add_sum_compl S piece
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hz)
  calc
    R * |Z| = R * |∑ i ∈ S, piece i| := by rw [hsum]
    _ ≤ R * ∑ i ∈ S, |piece i| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) hr.le
    _ ≤ ∑ _i ∈ S, E * |Z| := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      calc
        R * |piece i| ≤ R * (E * |source i|) := mul_le_mul_of_nonneg_left (hp i hi) hr.le
        _ = E * (R * |source i|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hs i hi) he
    _ = S.card * E * |Z| := by rw [sum_const,nsmul_eq_mul,mul_assoc]

end FormalDerivativeCollatz.Coupling
