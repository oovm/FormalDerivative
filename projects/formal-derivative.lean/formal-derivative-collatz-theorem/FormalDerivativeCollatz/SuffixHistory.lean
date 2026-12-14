import FormalDerivativeCollatz.OddEndpoint
import FormalDerivativeCollatz.ArrivalStrip

/-! Every nonempty suffix reads the same endpoint. Only the complete
word needs a congruence: the odd endpoint recovers all intermediate
odd quotients. The strict cap applies before the endpoint only. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

def SuffixCap (H y : ℕ) : List ℕ → Prop
  | [] => True
  | a :: w => 2^(a :: w).sum*y < 3^(a :: w).length*H + weight (a :: w) ∧
      SuffixCap H y w

def WordHistory (H y : ℕ) (w : List ℕ) : Prop :=
  (∀ a ∈ w, 0 < a) ∧ 2^w.sum*y ≡ weight w [MOD 3^w.length] ∧ SuffixCap H y w

variable {x a : ℕ → ℕ} {w : List ℕ} {y H i k : ℕ}

theorem block_endpoint (h : ∀ j, 2^a j*x (j+1) = 3*x j+1) (i k : ℕ) :
    iterate (branchBlock a i k) (x i) = x (i+k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [branchBlock,iterate_cons,← h i,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
      ih,show i+1+k = i+(k+1) by omega]

theorem block_affine_reading (h : ∀ j, 2^a j*x (j+1) = 3*x j+1) (ho : ∀ j, Odd (x j))
    (i k : ℕ) :
    2^(branchBlock a i k).sum*x (i+k) = 3^k*x i + weight (branchBlock a i k) := by
  have he := iterate_mul_pow_sum _ _ (realizes_branchBlock x a h ho i k)
  rwa [block_endpoint h,branchBlock_length] at he

theorem suffix_cap_iff (h : ∀ j, 2^a j*x (j+1) = 3*x j+1) (ho : ∀ j, Odd (x j))
    (i k H : ℕ) : SuffixCap H (x (i+k)) (branchBlock a i k) ↔
      ∀ j < k, x (i+j) < H := by
  induction k generalizing i with
  | zero => simp [branchBlock,SuffixCap]
  | succ k ih =>
    have head : 2^(branchBlock a i (k+1)).sum*x (i+(k+1)) <
        3^(branchBlock a i (k+1)).length*H + weight (branchBlock a i (k+1)) ↔ x i < H := by
      rw [block_affine_reading h ho,branchBlock_length,add_lt_add_iff_right]
      exact Nat.mul_lt_mul_left (by positivity)
    rw [branchBlock,SuffixCap]
    rw [branchBlock] at head
    rw [head,show i+(k+1) = i+1+k by omega,ih]
    constructor
    · rintro ⟨h0,ht⟩ (_|j) hj
      · exact h0
      · rw [show i+j.succ = i+1+j by omega]
        exact ht j (by omega)
    · intro ht
      exact ⟨ht 0 (by omega),fun j hj => by
        rw [show i+1+j = i+(j+1) by omega]; exact ht _ (by omega)⟩

theorem wordHistory_of_block (h : ∀ j, 2^a j*x (j+1) = 3*x j+1) (ho : ∀ j, Odd (x j))
    (hl : ∀ j < k, x (i+j) < H) : WordHistory H (x (i+k)) (branchBlock a i k) := by
  refine ⟨realizes_pos_of_odd _ _ (ho i) (realizes_branchBlock x a h ho i k),?_,
    (suffix_cap_iff h ho i k H).mpr hl⟩
  rw [block_affine_reading h ho,branchBlock_length]
  exact ((dvd_mul_right (3^k) (x i)).modEq_zero_nat.add_right _).trans (by rw [zero_add])

theorem wordHistory_iff (hy : Odd y) (hb : 3^w.length ≤ y) :
    WordHistory H y w ↔ ∃ x a : ℕ → ℕ,
      (∀ j, 2^a j*x (j+1) = 3*x j+1) ∧ (∀ j, Odd (x j)) ∧
      branchBlock a 0 w.length = w ∧ x w.length = y ∧ ∀ j < w.length, x j < H := by
  constructor
  · rintro ⟨hp,hm,hc⟩
    have hl : weight w ≤ 2^w.sum*y := (word_offset_upper w).trans
      ((Nat.mul_le_mul_right _ hb).trans_eq (mul_comm _ _))
    obtain ⟨n,he⟩ := (Nat.modEq_iff_exists_eq_add hl).mp hm.symm
    have ha : affineNum w n = 2^w.sum*y := by rw [affineNum,he,add_comm]
    obtain ⟨hn,hr⟩ := (odd_affine_endpoint_iff hp).mp ⟨y,hy,ha⟩
    obtain ⟨x,a,hx,h,ho⟩ := odd_orbit_exists hn
    subst n
    have hw := realizes_word_unique_of_odd _ w (x 0) hn
      (realizes_branchBlock x a h ho 0 w.length) hr (branchBlock_length _ _ _)
    have hy' : x (0+w.length) = y := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos w.sum)
      rw [← block_endpoint h,hw,iterate_mul_pow_sum _ _ hr]
      exact ha
    refine ⟨x,a,h,ho,hw,by simpa using hy',?_⟩
    have ht := suffix_cap_iff h ho 0 w.length H
    rw [hw,hy'] at ht
    simpa using ht.mp hc
  · rintro ⟨x,a,h,ho,hw,hx,hl⟩
    have he := wordHistory_of_block (i := 0) (k := w.length) (H := H) h ho (by simpa using hl)
    rwa [zero_add,hw,hx] at he

end FormalDerivativeCollatz
