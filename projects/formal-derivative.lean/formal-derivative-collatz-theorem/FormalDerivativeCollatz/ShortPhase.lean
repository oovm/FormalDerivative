import FormalDerivativeCollatz.DyadicSection
import FormalDerivativeCollatz.BlockCount
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Select a point of the original dyadic section inside a prescribed
short block. No change of the orbit or of the section is allowed. -/

namespace FormalDerivativeCollatz

open Real
set_option autoImplicit false
set_option maxHeartbeats 950000

theorem one_sided_phase_hit {x a : ℕ → ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {q : ℕ} (hq : RotationDenominator q) (hh : ∀ i < q, q^2 ≤ x i) :
    ∃ i < q, ∃ z : ℤ, 0 < binaryPhase (x i) - z ∧ binaryPhase (x i) - z < 5/(q:ℝ) := by
  obtain ⟨i,hi,z,hz⟩ := rotation_mesh_hit hq (binaryPhase (x 0)) (2/q)
  obtain ⟨t,hl,hu⟩ := odd_phase_drift h ho hq.pos hh hi.le
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have he : (i:ℝ)/q^2 ≤ 1/(q:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hp,one_mul,sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hp.le
  have ht := hu.trans he
  refine ⟨i,hi,z-t,?_⟩
  rw [abs_lt] at hz
  push_cast
  simp only [div_eq_mul_inv] at ht hz ⊢
  constructor <;> linarith

theorem dyadic_of_one_sided_phase {n q : ℕ} (hq : 150 ≤ q) (ho : Odd n) (hunit : n%3 ≠ 0)
    (hsize : n < 2*9^q) {z : ℤ}
    (hw' : 0 < binaryPhase n - z ∧ binaryPhase n - z < 5/(q:ℝ)) :
    DyadicSection n := by
  have hn : 0 < n := by have := Nat.odd_iff.mp ho; omega
  have hqr : (150:ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0:ℝ) < q := by linarith
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hsmall : 5/(q:ℝ) < 1 := (div_lt_one hqp).mpr (by linarith)
  have hb := dyadic_bounds hn
  have hd : (0:ℝ) < dyadicBase n := by unfold dyadicBase; positivity
  have hl : (Nat.log 2 n:ℝ) ≤ binaryPhase n := by
    rw [binaryPhase,le_div_iff₀ h₂,← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hb.1)
  have hu : binaryPhase n < (Nat.log 2 n:ℝ)+1 := by
    rw [binaryPhase,div_lt_iff₀ h₂,add_mul,one_mul,← log_pow,add_comm,
      ← log_mul (by norm_num) (by positivity)]
    exact log_lt_log hnp (by exact_mod_cast hb.2)
  have hza : z < (Nat.log 2 n:ℤ)+1 := by
    exact_mod_cast (show (z:ℝ) < (Nat.log 2 n:ℝ)+1 by linarith)
  have hzb : (Nat.log 2 n:ℤ) < z+1 := by
    exact_mod_cast (show (Nat.log 2 n:ℝ) < (z:ℝ)+1 by linarith)
  have he : z = (Nat.log 2 n:ℤ) := by omega
  have hf : log ((n:ℝ)/dyadicBase n) < 7/2/(q:ℝ) := by
    have h := hw'.2
    rw [he,Int.cast_natCast,binaryPhase,sub_lt_iff_lt_add,div_lt_iff₀ h₂,add_mul] at h
    rw [log_div hnp.ne' hd.ne',dyadicBase,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    have hg : 5/(q:ℝ)*log 2 < 7/2/(q:ℝ) := by
      rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hqp]
      linarith [Real.log_two_lt_d9]
    linarith
  have hg := (one_sub_inv_le_log_of_pos (by positivity :
    (0:ℝ) < n/(dyadicBase n:ℝ))).trans_lt hf
  rw [inv_div] at hg
  field_simp at hg
  have hdiff : 2*q*(n-dyadicBase n) < 7*n := by
    rw [← Nat.cast_lt (α := ℝ),Nat.cast_mul,Nat.cast_sub hb.1,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
    linarith
  refine ⟨ho,hunit,fun b _ hr hbn => ?_⟩
  have hbl : 2^b < 2*9^q :=
    ((Nat.le_mul_of_pos_right _ (pow_pos hr.pos 2)).trans hbn).trans_lt hsize
  have he₁ : 2^(3*b) < 2^(10*q) := by
    rw [mul_comm 3 b,pow_mul]
    refine (Nat.pow_lt_pow_left hbl (by decide : 3 ≠ 0)).trans_le ?_
    rw [mul_pow,← pow_mul,mul_comm q 3,pow_mul,pow_mul]
    have hu' : 2^3*729^q ≤ 1024^q := by
      have aux (k : ℕ) (hk : 7 ≤ k) : 8*729^k ≤ 1024^k := by
        induction k,hk using Nat.le_induction with
        | base => decide
        | succ k _ ih =>
          rw [pow_succ,pow_succ,← mul_assoc]
          exact Nat.mul_le_mul ih (by decide)
      exact aux q (by omega)
    exact hu'
  have hle : 3*b ≤ 10*q := le_of_not_gt fun hgt =>
    he₁.not_ge (Nat.pow_le_pow_right (by decide) hgt.le)
  have h₁ := Nat.mul_le_mul_right (n-dyadicBase n) hle
  have h₂' := Nat.mul_le_mul_right (n-dyadicBase n) hq
  rw [mul_assoc,mul_assoc] at h₁
  rw [mul_assoc] at hdiff
  omega

theorem short_first_dyadic_visit {x a : ℕ → ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {q : ℕ} (hq : RotationDenominator q) (hq' : 150 ≤ q)
    (hunit : x 0 % 3 ≠ 0) (hstart : 2*x 0 < 3*6^q)
    (hfloor : ∀ i < q, q^2 ≤ x i) :
    ∃ i < q, DyadicSection (x i) ∧ x i < 2*9^q ∧ ∀ j < i, ¬ DyadicSection (x j) := by
  classical
  have hbound (i : ℕ) (hi : i < q) : x i < 2*9^q := by
    have hb := shifted_orbit_envelope x a h ho q i hi.le
    have h₁ : x 0+1 ≤ 2*6^q := by omega
    have he : 3^q*(2*6^q) = 2^q*(2*9^q) := by
      rw [mul_left_comm,← mul_pow,mul_left_comm (2^q),← mul_pow]
      norm_num
    have hu := (hb.trans (Nat.mul_le_mul_left _ h₁)).trans_eq he
    exact Nat.le_of_mul_le_mul_left hu (Nat.two_pow_pos q)
  obtain ⟨i,hi,z,hz⟩ := one_sided_phase_hit h ho hq hfloor
  have hu : x i % 3 ≠ 0 := by
    cases i with
    | zero => exact hunit
    | succ i => exact odd_successor_unit h i
  have he : ∃ j, j < q ∧ DyadicSection (x j) :=
    ⟨i,hi,dyadic_of_one_sided_phase hq' (ho i) hu (hbound i hi) hz⟩
  obtain ⟨hl,hs⟩ := Nat.find_spec he
  exact ⟨_,hl,hs,hbound _ hl,fun j hj hp => Nat.find_min he hj ⟨hj.trans hl,hp⟩⟩

end FormalDerivativeCollatz
