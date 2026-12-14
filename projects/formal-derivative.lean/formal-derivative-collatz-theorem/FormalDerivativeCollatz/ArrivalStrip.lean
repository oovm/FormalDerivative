import FormalDerivativeCollatz.ArrivalWords
import FormalDerivativeCollatz.BlockCount

/-! The past of a first upward crossing costs at most eight divisions
per five odd steps on average. The additive offset pins its endpoint
modulo a power of three, giving at most one endpoint per word. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

def arrivalStrip (p : ℕ) : Finset ℕ :=
  let Q := 3^(5*p)
  (Ico (2*Q) (3*Q)).filter fun y => Odd y ∧
    ∃ w ∈ arrivalWords (8*p) (5*p), 2^w.sum*y ≡ weight w [MOD Q]

variable {p i t : ℕ} {x a : ℕ → ℕ}

theorem arrival_unique {y z : ℕ} {w : List ℕ}
    (hy : y ∈ Ico (2*3^(5*p)) (3*3^(5*p)))
    (hz : z ∈ Ico (2*3^(5*p)) (3*3^(5*p)))
    (he : 2^w.sum*y ≡ weight w [MOD 3^(5*p)])
    (hf : 2^w.sum*z ≡ weight w [MOD 3^(5*p)]) : y = z := by
  have hm := modEq_of_mul_left_cancel ((coprime_two_pow_three w.sum).pow_right (5*p))
    (he.trans hf.symm)
  obtain ⟨_,_⟩ := mem_Ico.mp hy
  obtain ⟨_,_⟩ := mem_Ico.mp hz
  rcases lt_trichotomy y z with h|h|h
  · have := hm.add_le_of_lt h
    omega
  · exact h
  · have := hm.symm.add_le_of_lt h
    omega

theorem arrival_strip_card (p : ℕ) :
    (arrivalStrip p).card * 32^p ≤ 3^(5*p)*27^p := by
  let Q := 3^(5*p)
  have hp (y : ℕ) (hy : y ∈ arrivalStrip p) :
      ∃ w ∈ arrivalWords (8*p) (5*p), 2^w.sum*y ≡ weight w [MOD Q] :=
    (mem_filter.mp hy).2.2
  choose! w hw he using hp
  have hcard : (arrivalStrip p).card ≤ (arrivalWords (8*p) (5*p)).card := by
    apply card_le_card_of_injOn w hw
    intro y hy z hz h
    have hm := he y hy
    rw [h] at hm
    exact arrival_unique (mem_filter.mp hy).1 (mem_filter.mp hz).1 hm (he z hz)
  have hb := (Nat.mul_le_mul_right (2^(5*p)) hcard).trans (arrivalWords_card _ _)
  rw [show 8*p = 5*p+3*p by omega,pow_add,pow_mul 3 3,pow_mul 2 5] at hb
  exact hb

theorem arrival_sum_bound {u y : ℕ} {w : List ℕ} (hw : w.length = 5*p)
    (hu : u < 2*3^(5*p)) (hy : 2*3^(5*p) ≤ y)
    (he : 2^w.sum*y = 3^(5*p)*u + weight w) : w.sum ≤ 8*p := by
  have hb := word_offset_upper w
  rw [hw] at hb
  have hh : 2^w.sum ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℕ)^(5*p))
    have hl := Nat.mul_le_mul_left (2^w.sum) hy
    nlinarith only [hl,hb,he]
  have hpow : 3^(5*p) ≤ 2^(8*p) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  by_contra! hgt
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8*p+1 ≤ w.sum by omega)
  rw [pow_succ] at hle
  omega

theorem arrival_of_crossing (h : ∀ k, 2^a k*x (k+1) = 3*x k+1)
    (ho : ∀ k, Odd (x k)) (ht : 5*p ≤ t)
    (hl : ∀ j < t, x j < 2*3^(5*p)) (hy : 2*3^(5*p) ≤ x t) (hp : 0 < p) :
    x t ∈ arrivalStrip p := by
  let i := t-5*p
  let w := branchBlock a i (5*p)
  have ht' : i + 5*p = t := Nat.sub_add_cancel ht
  have hi : x i < 2*3^(5*p) := hl i (by omega)
  have hstep := h (t-1)
  have hprev := hl (t-1) (by omega)
  have hs := (shortcut_odd_run (ho _) hstep (ho _)).1
  have hupper := Nat.mul_le_mul_right (x (t-1+1)) (Nat.le_self_pow hs.ne' 2)
  rw [hstep] at hupper
  have htwice : 2*x t ≤ 3*x (t-1)+1 := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ t by omega)] using hupper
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
    rw [he,ht',branchBlock_length] at hh
    exact hh
  have hlen : w.length = 5*p := branchBlock_length _ _ _
  have hb := arrival_sum_bound hlen hi hy hf
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hy,by omega⟩,ho t,
    w,mem_arrivalWords (realizes_pos_of_odd _ _ (ho i) hw) hlen hb,?_⟩
  rw [hf]
  exact ((dvd_mul_right (3^(5*p)) (x i)).modEq_zero_nat.add_right (weight w)).trans
    (by rw [zero_add])

end FormalDerivativeCollatz
