import FormalDerivativeCollatz.SuffixHistory
import FormalDerivativeCollatz.ArrivalPeaks

/-! The finite word test is exact in a high strip. A strict cap at the
threshold tests first passage; a cap one above y tests a weak peak. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

def CappedArrival (p H y : ℕ) : Prop :=
  Odd y ∧ ∃ w ∈ arrivalWords (8*p) (5*p), w.length = 5*p ∧ WordHistory H y w

def CappedOrbit (p H y : ℕ) : Prop :=
  ∃ x a : ℕ → ℕ, (∀ j, 2^a j*x (j+1) = 3*x j+1) ∧ (∀ j, Odd (x j)) ∧
    x (5*p) = y ∧ ∀ j < 5*p, x j < H

variable {p H y : ℕ} {x a : ℕ → ℕ}

theorem capped_word_budget {u : ℕ} {w : List ℕ} (hl : 2*3^(5*p) ≤ y) (hu : u ≤ y)
    (hw : w.length = 5*p) (he : 2^w.sum*y = 3^(5*p)*u + weight w) : w.sum ≤ 8*p := by
  by_cases hz : p = 0
  · rw [hz,mul_zero] at hw
    simp [List.eq_nil_of_length_eq_zero hw]
  have hoff := word_offset_upper w
  rw [hw] at hoff
  have hs : 2^w.sum ≤ 2*3^(5*p) := by
    have hpos : 0 < 3^(5*p) := by positivity
    apply Nat.le_of_mul_le_mul_right _ (show 0 < y by omega)
    have h1 := Nat.mul_le_mul_left (2^w.sum) hl
    have h2 := Nat.mul_le_mul_left (3^(5*p)) hu
    nlinarith only [h1,h2,he,hoff]
  have hlt : 3^(5*p) < 2^(8*p) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left (by decide) hz
  by_contra! hgt
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8*p+1 ≤ w.sum by omega)
  rw [pow_succ] at hh
  omega

theorem capped_arrival_iff (hl : 2*3^(5*p) ≤ y) (hh : H ≤ y+1) :
    CappedArrival p H y ↔ CappedOrbit p H y := by
  constructor
  · rintro ⟨ho,w,_,hw,hc⟩
    obtain ⟨x,a,h,hox,_,he,hb⟩ := (wordHistory_iff ho
      (show 3^w.length ≤ y by rw [hw]; omega)).mp hc
    rw [hw] at he hb
    exact ⟨x,a,h,hox,he,hb⟩
  · rintro ⟨x,a,h,ho,rfl,hb⟩
    let w := branchBlock a 0 (5*p)
    have hw : w.length = 5*p := branchBlock_length _ _ _
    have hp : x 0 ≤ x (5*p) := by
      by_cases hz : p = 0
      · simp [hz]
      have := hb 0 (by omega)
      omega
    have he := block_affine_reading h ho 0 (5*p)
    rw [zero_add] at he
    have hs := capped_word_budget hl hp hw he
    have hc := wordHistory_of_block (i := 0) (k := 5*p) (H := H) h ho (by simpa using hb)
    rw [zero_add] at hc
    exact ⟨ho _,w,mem_arrivalWords hc.1 hw hs,hw,hc⟩

theorem CappedArrival.residue (h : CappedArrival p H y) :
    Odd y ∧ ∃ w ∈ arrivalWords (8*p) (5*p), 2^w.sum*y ≡ weight w [MOD 3^(5*p)] := by
  obtain ⟨ho,w,hw,hl,_,he,_⟩ := h
  rw [hl] at he
  exact ⟨ho,w,hw,he⟩

def ExactArrival (p y : ℕ) : Prop :=
  2*3^(5*p) ≤ y ∧ CappedArrival p (2*3^(5*p)) y

theorem exact_arrival_iff :
    ExactArrival p y ↔ 2*3^(5*p) ≤ y ∧ CappedOrbit p (2*3^(5*p)) y := by
  unfold ExactArrival
  exact and_congr_right fun hl => capped_arrival_iff hl (by omega)

theorem ExactArrival.mem_strip (hp : 0 < p) (he : ExactArrival p y) :
    y ∈ arrivalStrip p := by
  obtain ⟨hy,x,a,h,ho,rfl,hb⟩ := exact_arrival_iff.mp he
  exact arrival_of_crossing h ho le_rfl hb hy hp

theorem capped_at_time (h : ∀ j, 2^a j*x (j+1) = 3*x j+1) (ho : ∀ j, Odd (x j))
    {t : ℕ} (ht : 5*p ≤ t) (hl : 2*3^(5*p) ≤ x t) (hh : H ≤ x t+1)
    (hb : ∀ j < 5*p, x (t-5*p+j) < H) : CappedArrival p H (x t) := by
  apply (capped_arrival_iff hl hh).mpr
  exact ⟨fun j => x (t-5*p+j),fun j => a (t-5*p+j),
    fun j => by simpa only [add_assoc] using h (t-5*p+j),fun _ => ho _,
    congrArg x (Nat.sub_add_cancel ht),hb⟩

end FormalDerivativeCollatz
