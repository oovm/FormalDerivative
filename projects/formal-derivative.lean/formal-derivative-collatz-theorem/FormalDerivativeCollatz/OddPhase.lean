import FormalDerivativeCollatz.RotationMesh
import FormalDerivativeCollatz.OrdinaryEquivalence

/-! The logarithm of the input derivative records the rotation of the
binary significand. The actual addition contributes a positive error. -/

namespace FormalDerivativeCollatz

open Real
set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable def binaryPhase (n : ℕ) : ℝ := log n / log 2

def PhaseWindow (q : ℕ) (θ : ℝ) (n : ℕ) : Prop :=
  ∃ z : ℤ, |binaryPhase n - θ - z| < 3/(q:ℝ)

theorem odd_phase_step {m n a : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : 2^a*n = 3*m+1) :
    0 ≤ binaryPhase n - binaryPhase m - binaryAngle + a ∧
    binaryPhase n - binaryPhase m - binaryAngle + a ≤ 1/(m:ℝ) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hl : 1/2 ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this
    linarith
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hu : (2:ℝ)^a*n = (3*m:ℝ)*(1+1/(3*m)) := by
    rw [show (2:ℝ)^a*n = 3*m+1 by exact_mod_cast he]
    field_simp
  have hh := congrArg log hu
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at hh
  have hf : binaryPhase n - binaryPhase m - binaryAngle + a =
      log (1+1/(3*m:ℝ))/log 2 := by
    unfold binaryPhase binaryAngle
    rw [← sub_div,← sub_div,← eq_sub_iff_add_eq,div_sub' h₂.ne']
    congr 1
    linarith
  rw [hf]
  refine ⟨div_nonneg (log_nonneg (by simp)) h₂.le,?_⟩
  apply (div_le_iff₀ h₂).mpr
  have hb := log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+1/(3*m:ℝ))
  refine hb.trans ?_
  field_simp
  linarith

variable {x a : ℕ → ℕ}

theorem odd_phase_drift (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {q : ℕ} (hq : 0 < q) (hh : ∀ i < q, q^2 ≤ x i) {j : ℕ} (hj : j ≤ q) :
    ∃ t : ℕ, 0 ≤ binaryPhase (x j) - binaryPhase (x 0) - j*binaryAngle + t ∧
      binaryPhase (x j) - binaryPhase (x 0) - j*binaryAngle + t ≤ (j:ℝ)/q^2 := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨t,hl,hu⟩ := ih (by omega)
    have hx (i : ℕ) : 0 < x i := by have := Nat.odd_iff.mp (ho i); omega
    have he := odd_phase_step (hx j) (hx (j+1)) (h j)
    have hw : 1/(x j:ℝ) ≤ 1/(q:ℝ)^2 :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hh j hj)
    refine ⟨t+a j,?_⟩
    push_cast
    rw [add_div]
    constructor <;> linarith

theorem high_odd_phase_hit (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {q : ℕ} (hq : RotationDenominator q) (hh : ∀ i < q, q^2 ≤ x i) (θ : ℝ) :
    ∃ i < q, PhaseWindow q θ (x i) := by
  obtain ⟨i,hi,z,hz⟩ := rotation_mesh_hit hq (binaryPhase (x 0)) θ
  obtain ⟨t,hl,hu⟩ := odd_phase_drift h ho hq.pos hh hi.le
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have he : (i:ℝ)/q^2 ≤ 1/(q:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hp,one_mul,sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hp.le
  have ht := hu.trans he
  refine ⟨i,hi,z-t,?_⟩
  rw [abs_lt] at hz ⊢
  push_cast
  have hh' : 0 < (q:ℝ)⁻¹ := by positivity
  simp only [div_eq_mul_inv] at ht hz ⊢
  constructor <;> linarith

end FormalDerivativeCollatz
