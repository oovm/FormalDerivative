import FormalDerivativeCollatz.OddSection
import Mathlib.Data.Nat.Log

/-! A one-sided phase window gives a short initial interval in a dyadic
block. The section tests the integer alone, without an orbit oracle. -/

namespace FormalDerivativeCollatz

open Finset Real
set_option autoImplicit false
set_option maxHeartbeats 900000

def dyadicBase (n : ℕ) : ℕ := 2^(Nat.log 2 n)

theorem dyadic_bounds {n : ℕ} (hn : 0 < n) :
    dyadicBase n ≤ n ∧ n < 2*dyadicBase n := by
  refine ⟨Nat.pow_log_le_self 2 hn.ne',?_⟩
  simpa only [dyadicBase,pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

theorem right_phase_offset {q n : ℕ} (hq : 6 < q) (hn : 0 < n)
    (hw : PhaseWindow q (3/(q:ℝ)) n) :
    q*(n-dyadicBase n) < 12*dyadicBase n := by
  obtain ⟨z,hz⟩ := hw
  rw [abs_lt] at hz
  have hqr : (6:ℝ) < q := by exact_mod_cast hq
  have hqp : (0:ℝ) < q := by linarith
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₂' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hw' : 0 < binaryPhase n - z ∧ binaryPhase n - z < 6/(q:ℝ) := by
    simp only [div_eq_mul_inv] at hz ⊢
    constructor <;> linarith
  have hsmall : 6/(q:ℝ) < 1 := (div_lt_one hqp).mpr hqr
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
  have hf : log ((n:ℝ)/dyadicBase n) < 6/(q:ℝ) := by
    have h := hw'.2
    rw [he,Int.cast_natCast,binaryPhase,sub_lt_iff_lt_add,div_lt_iff₀ h₂,add_mul] at h
    rw [log_div hnp.ne' hd.ne',dyadicBase,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    linarith [mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 6/q) h₂']
  have hg := (one_sub_inv_le_log_of_pos (by positivity :
    (0:ℝ) < n/(dyadicBase n:ℝ))).trans_lt hf
  rw [inv_div] at hg
  have hu' : (n:ℝ) < 2*dyadicBase n := by exact_mod_cast hb.2
  rw [← Nat.cast_lt (α := ℝ),Nat.cast_mul,Nat.cast_sub hb.1,Nat.cast_mul,Nat.cast_ofNat]
  field_simp at hg
  linarith

def DyadicSection (n : ℕ) : Prop :=
  Odd n ∧ n%3 ≠ 0 ∧ ∀ q : ℕ, 6 < q → RotationDenominator q → 2^q*q^2 ≤ n →
    q*(n-dyadicBase n) < 12*dyadicBase n

theorem dyadic_section : OddSection DyadicSection := by
  classical
  intro x a h ho
  obtain ⟨t,ht,_,hu,hmin⟩ := odd_tail_minimum h ho (m := 1) (by decide)
  let Q := (range (x t+1)).filter fun q => 6 < q ∧ RotationDenominator q ∧ q^2 ≤ x t
  have hmem {b : ℕ} (hb : 6 < b) (hbr : RotationDenominator b) (hb' : b^2 ≤ x t) :
      b ∈ Q := by
    have : b ≤ b^2 := Nat.le_self_pow (by decide) _
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hb,hbr,hb'⟩
  by_cases he : Q.Nonempty
  · let q := Q.max' he
    obtain ⟨_,hq,hqr,hq'⟩ := mem_filter.mp (show q ∈ Q from Q.max'_mem he)
    have hs : ∀ j, 2^a (t+j)*x (t+(j+1)) = 3*x (t+j)+1 :=
      fun j => by rw [← add_assoc]; exact h _
    have hf (j : ℕ) : x t ≤ x (t+j) := by
      obtain ⟨k,hk⟩ := ordinary_reaches_odd (x := fun v => x (t+v))
        (a := fun v => a (t+v)) hs (fun _ => ho _) j
      rw [← hk]
      exact hmin k
    obtain ⟨i,hi,hw⟩ := high_odd_phase_hit (x := fun v => x (t+v))
      (a := fun v => a (t+v)) hs (fun _ => ho _) hqr (fun j _ => hq'.trans (hf j)) (3/q)
    have hn : 0 < x (t+i) := by have := Nat.odd_iff.mp (ho (t+i)); omega
    have hoff := right_phase_offset hq hn hw
    refine ⟨t+i,ho _,?_,fun b hb hbr hb' => ?_⟩
    · rw [show t+i = t+i-1+1 by omega]
      exact odd_successor_unit h _
    have hle : b ≤ q := by
      by_contra! hgt
      have hx := odd_orbit_doubling_bound (x := fun v => x (t+v))
        (a := fun v => a (t+v)) hs (fun _ => ho _) i
      have haux : 2^b*b^2 ≤ 2^b*x t :=
        hb'.trans (hx.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))))
      exact hgt.not_ge (le_max' Q b (hmem hb hbr
        (Nat.le_of_mul_le_mul_left haux (by positivity))))
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hoff
  · refine ⟨t,ho _,hu,fun b hb hbr hb' => ?_⟩
    exact (he ⟨b,hmem hb hbr ((Nat.le_mul_of_pos_left _ (by positivity)).trans hb')⟩).elim

theorem no_escape_iff_dyadic_contraction :
    NoSummableEscape ↔ SectionContraction DyadicSection :=
  dyadic_section.no_escape_iff_contraction

theorem collatz_iff_dyadic_descent :
    IntegerCollatz ↔ SectionDescent DyadicSection :=
  dyadic_section.collatz_iff_descent

end FormalDerivativeCollatz
