import FormalDerivativeCollatz.FirstMissingLevel

/-! Localize an isolated failure in an arbitrary open interval after an
arbitrarily large dyadic dilation. No initial convergence in that interval
is assumed. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem odd_hit_inside_unit_cell {a : ℕ} (ha : 0 < a) :
    ∃ j n : ℕ, 2^j*a < n ∧ n < 2^j*(a+1) ∧ Odd n ∧ HitsOne n := by
  obtain ⟨j,n,d,hl,hu,_,he⟩ :=
    unit_inside_dyadic_interval ha (Nat.lt_succ_self a) (by decide : 1%3 ≠ 0)
  suffices aux : ∀ i m : ℕ, 2^i*a < m → m < 2^i*(a+1) → HitsOne m →
      ∃ k z : ℕ, 2^k*a < z ∧ z < 2^k*(a+1) ∧ Odd z ∧ HitsOne z from
    aux j n hl hu ⟨d,he⟩
  intro i
  induction i with
  | zero =>
    intro m hl hu
    simp only [pow_zero,one_mul] at hl hu
    omega
  | succ i ih =>
    intro m hl hu h
    by_cases ho : Odd m
    · exact ⟨i+1,m,hl,hu,ho,h⟩
    rw [pow_succ',mul_assoc] at hl hu
    rw [Nat.odd_iff] at ho
    have he : m = 2*(m/2) := by omega
    rw [he,hitsOne_double] at h
    exact ih (m/2) (by omega) (by omega) h

theorem odd_hit_adjacent {n : ℕ} (ho : Odd n) (hn : HitsOne n) :
    HitsOne (4*n) ∧ HitsOne (4*n+1) := by
  have hs : HitsOne (3*n+1) := by
    simpa [ordinary,Nat.odd_iff.mp ho] using (hitsOne_iff_iterate n 1).mp hn
  have h4 (x : ℕ) : HitsOne (4*x) ↔ HitsOne x := by
    rw [show 4*x=2*(2*x) by omega,hitsOne_double,hitsOne_double]
  refine ⟨(h4 n).mpr hn,(hitsOne_iff_iterate _ 1).mpr ?_⟩
  rw [show ordinary^[1] (4*n+1) = 4*(3*n+1) by
    simp [ordinary,show (4*n+1)%2 = 1 by omega]
    <;> omega]
  exact (h4 _).mpr hs

theorem hit_pair_inside_unit_cell {a : ℕ} (ha : 0 < a) :
    ∃ j n : ℕ, 2^j*a < n ∧ n+1 < 2^j*(a+1) ∧ HitsOne n ∧ HitsOne (n+1) := by
  obtain ⟨j,n,hl,hu,ho,hn⟩ := odd_hit_inside_unit_cell ha
  refine ⟨2+j,4*n,?_,?_,odd_hit_adjacent ho hn⟩ <;>
    rw [pow_add,mul_assoc] <;> norm_num <;> omega

theorem isolated_miss_in_every_cell (hf : ¬ IntegerCollatz) {a : ℕ} (ha : 0 < a) :
    ∃ j k : ℕ, 2^j*a < k ∧ k+1 < 2^j*(a+1) ∧ IsolatedMiss k := by
  obtain ⟨i,n,hl,hu,h₀,h₁⟩ := hit_pair_inside_unit_cell ha
  have hs : ∀ x, n ≤ x → x ≤ n+1 → HitsOne x := by
    intro x hx hy
    rcases (show x = n ∨ x = n+1 by omega) with rfl|rfl <;> assumption
  obtain ⟨j,k,hk,hk',hm,_⟩ :=
    isolated_miss_in_every_hit_interval hf (show 0 < n by omega) (Nat.lt_succ_self n) hs
  refine ⟨j+i,k,?_,?_,hm⟩ <;> rw [pow_add,mul_assoc]
  · exact (Nat.mul_lt_mul_of_pos_left hl (by positivity)).trans_le hk
  · exact (Nat.succ_le_of_lt hk').trans_lt (Nat.mul_lt_mul_of_pos_left hu (by positivity))

theorem isolated_miss_at_arbitrary_depth (hf : ¬ IntegerCollatz)
    {a b : ℕ} (ha : 0 < a) (hab : a < b) (B : ℕ) :
    ∃ j > B, ∃ k, 2^j*a < k ∧ k+1 < 2^j*b ∧ IsolatedMiss k := by
  obtain ⟨i,k,hl,hu,hm⟩ :=
    isolated_miss_in_every_cell hf (show 0 < 2^(B+1)*a by positivity)
  refine ⟨i+(B+1),by omega,k,?_,?_,hm⟩ <;> rw [pow_add,mul_assoc]
  · exact hl
  · exact hu.trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt
      (Nat.mul_lt_mul_of_pos_left hab (by positivity))))

theorem integerCollatz_iff_eventual_midpoints :
    IntegerCollatz ↔ ∃ a b B : ℕ, 0 < a ∧ a < b ∧ ∀ j > B, ∀ k,
      2^j*a < k → k+1 < 2^j*b → HitsOne k → HitsOne (k+1) → HitsOne (2*k+1) := by
  constructor
  · intro h
    exact ⟨1,2,0,by decide,by decide,fun _ _ _ _ _ _ _ => h _ (by omega)⟩
  · rintro ⟨a,b,B,ha,hab,h⟩
    by_contra hf
    obtain ⟨j,hj,k,hl,hu,h₀,hm,h₁⟩ := isolated_miss_at_arbitrary_depth hf ha hab B
    exact hm (h j hj k hl hu h₀ h₁)

end FormalDerivativeCollatz
