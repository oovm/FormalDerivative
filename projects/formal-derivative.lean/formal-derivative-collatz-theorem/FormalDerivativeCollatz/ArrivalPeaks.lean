import FormalDerivativeCollatz.ArrivalStrip

/-! A peak need only dominate the single point five p odd ticks back.
Its height selects p; the residue test itself requires no history. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

def peakStrip (p : ℕ) : Finset ℕ :=
  let Q := 3^(5*p)
  (Ico (2*Q) (486*Q)).filter fun y => Odd y ∧
    ∃ w ∈ arrivalWords (8*p) (5*p), 2^w.sum*y ≡ weight w [MOD Q]

def TriadicPeak (y : ℕ) : Prop := y = 1 ∨ ∃ p, y ∈ peakStrip p

variable {p i t : ℕ} {x a : ℕ → ℕ}

theorem peak_strip_card (p : ℕ) :
    (peakStrip p).card * 32^p ≤ 484 * 3^(5*p)*27^p := by
  let Q := 3^(5*p)
  have hQ : 0 < Q := by unfold Q; positivity
  have hp (y : ℕ) (hy : y ∈ peakStrip p) :
      ∃ w ∈ arrivalWords (8*p) (5*p), 2^w.sum*y ≡ weight w [MOD Q] :=
    (mem_filter.mp hy).2.2
  choose! w hw he using hp
  have hj (y : ℕ) (hy : y ∈ peakStrip p) : y/Q ∈ Ico 2 486 := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hy).1
    exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hQ).mpr hl,(Nat.div_lt_iff_lt_mul hQ).mpr hu⟩
  have hc : (peakStrip p).card ≤ ((Ico 2 486) ×ˢ (arrivalWords (8*p) (5*p))).card := by
    apply card_le_card_of_injOn (fun y => (y/Q,w y))
      (fun y hy => mem_product.mpr ⟨hj _ hy,hw _ hy⟩)
    intro y hy z hz h
    obtain ⟨ht,hw'⟩ := Prod.mk.inj h
    have hm := he y hy
    rw [hw'] at hm
    have hmod : y % Q = z % Q := modEq_of_mul_left_cancel
      ((coprime_two_pow_three (w z).sum).pow_right (5*p)) (hm.trans (he z hz).symm)
    exact (Nat.mod_add_div y Q).symm.trans (by rw [hmod,ht,Nat.mod_add_div])
  rw [card_product,Nat.card_Ico] at hc
  have ht := Nat.mul_le_mul_right (2^(5*p)) hc
  rw [mul_assoc] at ht
  have hb := ht.trans (Nat.mul_le_mul_left _ (arrivalWords_card _ _))
  rw [show 8*p = 5*p+3*p by omega,pow_add,pow_mul 3 3,pow_mul 2 5,← mul_assoc] at hb
  exact hb

theorem peak_height_index {y : ℕ} (hy : 2 ≤ y) :
    ∃ p : ℕ, 2*3^(5*p) ≤ y ∧ y < 486*3^(5*p) := by
  let p := Nat.log 243 (y/2)
  have hl : 243^p ≤ y/2 := Nat.pow_log_le_self 243 (by omega)
  have hu : y/2 < 243^(p+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hu
  refine ⟨p,?_⟩
  rw [pow_mul]
  change 2*243^p ≤ y ∧ y < 486*243^p
  omega

theorem peak_of_block (h : ∀ k, 2^a k*x (k+1) = 3*x k+1)
    (ho : ∀ k, Odd (x k)) (ht : 5*p ≤ t)
    (hl : 2*3^(5*p) ≤ x t) (hu : x t < 486*3^(5*p))
    (hp : x (t-5*p) ≤ x t) : x t ∈ peakStrip p := by
  let i := t-5*p
  let w := branchBlock a i (5*p)
  have hw : Realizes w (x i) := realizes_branchBlock x a h ho _ _
  have he (j k : ℕ) : iterate (branchBlock a j k) (x j) = x (j+k) := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [branchBlock,iterate_cons,← h j,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
        ih,show j+1+k = j+(k+1) by omega]
  have hf : 2^w.sum*x t = 3^(5*p)*x i + weight w := by
    have hh := iterate_mul_pow_sum _ _ hw
    unfold w at hh
    rw [he,show i+5*p = t from Nat.sub_add_cancel ht,branchBlock_length] at hh
    exact hh
  have hlen : w.length = 5*p := branchBlock_length _ _ _
  have hb : w.sum ≤ 8*p := by
    by_cases hzero : p = 0
    · simp [w,hzero,branchBlock]
    have hoff := word_offset_upper w
    rw [hlen] at hoff
    have hs : 2^w.sum ≤ 2*3^(5*p) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < x t by have := Nat.odd_iff.mp (ho t); omega)
      have h1 := Nat.mul_le_mul_left (2^w.sum) hl
      have h2 := Nat.mul_le_mul_left (3^(5*p)) (show x i ≤ x t from hp)
      nlinarith only [h1,h2,hf,hoff]
    have hlt : 3^(5*p) < 2^(8*p) := by
      rw [pow_mul,pow_mul]
      exact Nat.pow_lt_pow_left (by decide) hzero
    by_contra! hgt
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8*p+1 ≤ w.sum by omega)
    rw [pow_succ] at hh
    omega
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hu⟩,ho t,
    w,mem_arrivalWords (realizes_pos_of_odd _ _ (ho i) hw) hlen hb,?_⟩
  rw [hf]
  exact ((dvd_mul_right (3^(5*p)) (x i)).modEq_zero_nat.add_right (weight w)).trans
    (by rw [zero_add])

end FormalDerivativeCollatz
