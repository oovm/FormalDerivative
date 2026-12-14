import FormalDerivativeCollatz.HistorySection
import FormalDerivativeCollatz.GrowingVisit
import FormalDerivativeCollatz.ShiftedRun

/-! An explicit exact arrival. In shifted coordinates a long run of
unit exponents is followed by the three exponents 2,1,1. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {x a : ℕ → ℕ} {L p y : ℕ}

private theorem arrival_finish (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hx : x L + 1 = 46*3^L)
    (hy : 8*y = 621*3^L+1) (ho' : Odd y) :
    x (L+3) = y ∧ x (L+1) < 54*3^L ∧ x (L+2) < 54*3^L := by
  have he : affineNum [2,1,1] (x L) = 2 ^ ([2,1,1] : List ℕ).sum*y := by
    change 27*x L+29 = 16*y
    omega
  have hr : Realizes [2,1,1] (x L) :=
    ((odd_affine_endpoint_iff (w := [2,1,1]) (by decide)).mp ⟨y,ho',he⟩).2
  have hw := realizes_word_unique_of_odd _ [2,1,1] (x L) (ho L)
    (realizes_branchBlock x a h ho L 3) hr (branchBlock_length _ _ _)
  have ht := block_endpoint h L 3
  rw [hw] at ht
  have ha : x (L+3) = y := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos ([2,1,1] : List ℕ).sum)
    rw [← ht,iterate_mul_pow_sum _ _ hr]
    exact he
  simp only [branchBlock,List.cons.injEq,and_true] at hw
  have hb := h L
  have hc := h (L+1)
  rw [hw.1,show (2:ℕ)^2 = 4 by decide] at hb
  rw [hw.2.1,pow_one] at hc
  change 2*x (L+2) = 3*x (L+1)+1 at hc
  exact ⟨ha,by linarith only [hx,hb],by linarith only [hx,hb,hc]⟩

theorem arrival_family_path (hp : 0 < p) (hy : 8*y = 23*3^(5*p)+1) (ho' : Odd y) :
    ∃ x a : ℕ → ℕ, (∀ j, 2^a j*x (j+1) = 3*x j+1) ∧ (∀ j, Odd (x j)) ∧
      x 0 + 1 = 23*2^(5*p-2) ∧ x (5*p) = y ∧ ∀ j < 5*p, x j < 2*3^(5*p) := by
  let L := 5*p-3
  have hk : 5*p = L+3 := by unfold L; omega
  let n := 23*2^(L+1)-1
  have hn : n+1 = 23*2^(L+1) := Nat.sub_add_cancel (show 0 < 23*2^(L+1) by positivity)
  have hno : Odd n := by
    rw [pow_succ] at hn
    rw [Nat.odd_iff]
    omega
  obtain ⟨x,a,hx,h,ho⟩ := odd_orbit_exists hno
  have hs : x 0 + 1 = 23*2^(L+1) := by rw [hx,hn]
  have hg := growing_prefix_of_dvd h ho (R := L) (by rw [hs]; exact dvd_mul_left _ _)
  have ht := unit_run_transport x a h (i := 0) (t := L)
    (fun j hj => by simpa using (hg j hj).1)
  rw [zero_add,hs] at ht
  have hL : x L + 1 = 46*3^L := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos L)
    rw [ht,pow_succ]
    ring
  have hsmall (j : ℕ) (hj : j ≤ L) : x j ≤ x L := by
    have hm := shifted_orbit_envelope x a h ho L j hj
    rw [hs,← ht] at hm
    exact Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_left hm (Nat.two_pow_pos _))
  have hQ : 3^(5*p) = 3^L*27 := by rw [hk,pow_add]; rfl
  have hE : 8*y = 621*3^L+1 := by rw [hy,hQ]; ring
  obtain ⟨he,hb,hc⟩ := arrival_finish h ho hL hE ho'
  refine ⟨x,a,h,ho,by rw [show 5*p-2 = L+1 by omega,hs],by rw [hk,he],?_⟩
  intro j hj
  rw [hQ]
  rcases le_or_gt j L with hj'|hj'
  · have := hsmall j hj'
    omega
  rcases (show j = L+1 ∨ j = L+2 by omega) with rfl|rfl <;> omega

theorem arrival_family (hp : 0 < p) (hy : 8*y = 23*3^(5*p)+1) (ho' : Odd y) :
    ExactArrival p y ∧ HistoryPeak y := by
  obtain ⟨x,a,h,ho,_,he,hl⟩ := arrival_family_path hp hy ho'
  have hq : 0 < 3^(5*p) := by positivity
  have hlo : 2*3^(5*p) ≤ y := by omega
  refine ⟨exact_arrival_iff.mpr ⟨hlo,x,a,h,ho,he,hl⟩,
    Or.inr ⟨p,hlo,by omega,(capped_arrival_iff hlo le_rfl).mpr ⟨x,a,h,ho,he,?_⟩⟩⟩
  exact fun j hj => (hl j hj).trans_le (by omega)

end FormalDerivativeCollatz
