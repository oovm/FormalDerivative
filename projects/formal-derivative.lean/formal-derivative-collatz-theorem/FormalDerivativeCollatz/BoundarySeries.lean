import FormalDerivativeCollatz.BoundaryScales

/-! Sum the dyadic error by charging newly encountered pairs to the
reciprocal weight of their index. The terminal mass is retained. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

def ThinJumps (P : ℕ → Prop) : Prop :=
  Summable fun k : ℕ => |pairJump P k| / ((k:ℝ)+1)

noncomputable def harmonicJumps (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, |pairJump P k| / ((k:ℝ)+1)

variable {P : ℕ → Prop}

theorem jump_block_cost (P : ℕ → Prop) {A B : ℕ} (h : A ≤ B) :
    jumpMass P B - jumpMass P A ≤ B * (harmonicJumps P B - harmonicJumps P A) := by
  unfold jumpMass harmonicJumps
  rw [← sum_Ico_eq_sub _ h,← sum_Ico_eq_sub _ h,mul_sum]
  apply sum_le_sum
  intro i hi
  have hb : (i:ℝ)+1 ≤ B := by exact_mod_cast (mem_Ico.mp hi).2
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

theorem jump_series_partial (P : ℕ → Prop) (N r : ℕ) :
    (∑ j ∈ range r, jumpMass P (2^j*N) / (2:ℝ)^j) +
      2*(jumpMass P (2^r*N) / (2:ℝ)^r) ≤ 2*N*harmonicJumps P (2^r*N) := by
  induction r with
  | zero =>
    have h := jump_block_cost P (Nat.zero_le N)
    simp [jumpMass,harmonicJumps] at h ⊢
    linarith
  | succ r ih =>
    have h := jump_block_cost P (Nat.mul_le_mul_right N
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ r)))
    push_cast at h
    have hh : (jumpMass P (2^(r+1)*N) - jumpMass P (2^r*N)) / (2:ℝ)^r ≤
        2*N * (harmonicJumps P (2^(r+1)*N) - harmonicJumps P (2^r*N)) := by
      rw [div_le_iff₀ (by positivity)]
      apply h.trans_eq
      rw [pow_succ (2:ℝ)]
      ring
    rw [sum_range_succ,pow_succ (2:ℝ)]
    rw [sub_div] at hh
    linarith [show 2*(jumpMass P (2^(r+1)*N) / ((2:ℝ)^r*2)) =
      jumpMass P (2^(r+1)*N) / (2:ℝ)^r by ring]

theorem ThinJumps.jump_series (hj : ThinJumps P) (N : ℕ) :
    Summable fun j : ℕ => jumpMass P (2^j*N) / (2:ℝ)^j := by
  unfold ThinJumps at hj
  have hp (n : ℕ) : 0 ≤ jumpMass P n := sum_nonneg (fun _ _ => abs_nonneg _)
  apply summable_of_sum_range_le
    (c := 2*N*(∑' k : ℕ, |pairJump P k| / ((k:ℝ)+1))) (fun j => by
      exact div_nonneg (hp _) (by positivity))
  intro r
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (hj.sum_le_tsum (range (2^r*N)) (fun _ _ => by positivity)) (by positivity : 0 ≤ 2*(N:ℝ)))
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (div_nonneg (hp _) (by positivity)))).trans
    (jump_series_partial P N r)

theorem splitMass_nonneg (P : ℕ → Prop) (N : ℕ) : 0 ≤ splitMass P N :=
  sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem OrbitInvariant.split_series_partial (hP : OrbitInvariant P) (N r : ℕ) :
    (∑ j ∈ range r, splitMass P (2^j*N) / (2:ℝ)^j) +
      2*(splitMass P (2^r*N) / (2:ℝ)^r) ≤ 2*splitMass P N +
        8*∑ j ∈ range r, jumpMass P (2^(j+1)*N) / (2:ℝ)^(j+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := hP.split_mass_step (2^r*N)
    rw [← mul_assoc,← pow_succ'] at h
    have hd := div_le_div_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^r)
    rw [add_div,mul_div_assoc] at hd
    rw [sum_range_succ,sum_range_succ (fun j => jumpMass P (2^(j+1)*N) / (2:ℝ)^(j+1)),
      pow_succ (2:ℝ)]
    simp only [← div_div]
    linarith

theorem OrbitInvariant.split_series (hP : OrbitInvariant P) (hj : ThinJumps P) (N : ℕ) :
    Summable fun j : ℕ => splitMass P (2^j*N) / (2:ℝ)^j := by
  let f := fun j : ℕ => jumpMass P (2^(j+1)*N) / (2:ℝ)^(j+1)
  have hf : Summable f := (summable_nat_add_iff 1).mpr (hj.jump_series N)
  apply summable_of_sum_range_le (c := 2*splitMass P N + 8*∑' i, f i)
    (fun _ => div_nonneg (splitMass_nonneg _ _) (by positivity))
  intro r
  have h := hP.split_series_partial N r
  have hle := hf.sum_le_tsum (range r) (fun i _ => div_nonneg
    (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity))
  have hp := div_nonneg (splitMass_nonneg P (2^r*N)) (by positivity : 0 ≤ (2:ℝ)^r)
  unfold f at hle
  linarith

end FormalDerivativeCollatz
