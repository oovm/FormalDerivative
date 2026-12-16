import FormalDerivativeCollatz.CoupledGainFuture

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- A run of unit exponents raises every subsequent odd input until
    the chosen final exponent. -/
theorem gain_delay_run {x a : ℕ → ℕ} (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (i n b : ℕ) (hw : branchBlock a i (n+1) = List.replicate n 1 ++ [b]) :
    (∀ k ≤ n, x i ≤ x (i+k)) ∧ a (i+n) = b := by
  induction n generalizing i with
  | zero =>
    simp only [branchBlock,List.replicate_zero,List.nil_append,List.cons.injEq,
      and_true] at hw
    exact ⟨fun k hk => by simp [show k = 0 by omega],by simpa using hw⟩
  | succ n ih =>
    rw [branchBlock,List.replicate_succ,List.cons_append,List.cons.injEq] at hw
    obtain ⟨hg,he⟩ := ih (i+1) hw.2
    have hs := h i
    rw [hw.1,pow_one] at hs
    refine ⟨?_,by rwa [show i+n.succ = i+1+n by omega]⟩
    rintro (_|k) hk
    · exact le_rfl
    rw [show i+k.succ = i+1+k by omega]
    exact (show x i ≤ x (i+1) by omega).trans (hg k (by omega))

/-- With the same comparison at times zero and six and identical
    floors, every first descent time from thirteen on actually occurs.
    The starting parameter can be chosen above any prescribed bound. -/
theorem exact_gain_prescribed_descent (N B : ℕ) :
    ∃ t ≥ B, t < B+2^(2*N+14) ∧ ∃ x a : ℕ → ℕ, x 0 = 63+262144*t ∧
      (∀ i, 2^a i*x (i+1) = 3*x i+1) ∧ (∀ i, Odd (x i)) ∧
      lagLevel x 0 6 < lagLevel x 6 6 ∧
      gainDigit x 0 6 = 9 ∧ gainDigit x 6 6 = 9 ∧
      (∀ k : ℕ, 0 < k → k < 13+N → x 0 < x k) ∧ x (13+N) < x 0 := by
  let w := List.replicate N 1 ++ [N+14]
  have hw : ∀ i ∈ w, 0 < i := by
    intro i hi
    simp [w] at hi
    omega
  obtain ⟨t,hb,ht,x,a,hx,h,ho,hl,hg,hf,hf',he⟩ := exact_gain_free_future hw B
  have hs : w.sum = 2*N+14 := by simp [w,List.sum_replicate]; omega
  rw [hs] at ht
  rw [show w.length = N+1 by simp [w]] at he
  obtain ⟨hr,ha⟩ := gain_delay_run h 12 N (N+14) he
  refine ⟨t,hb,ht,x,a,hx,h,ho,hg,hf,hf',?_,?_⟩
  · intro k hk hk'
    by_cases hu : k ≤ 12
    · exact hl k hk hu
    have hh := hr (k-12) (by omega)
    rw [Nat.add_sub_of_le (by omega : 12 ≤ k)] at hh
    exact (hl 12 (by decide) le_rfl).trans_le hh
  have hm := prefix_shift_height h ho (Nat.zero_le (12+N))
  rw [Nat.sub_zero] at hm
  have heq := h (12+N)
  rw [ha,show N+14 = (12+N)+2 by omega,pow_add,pow_two,
    show 12+N+1 = 13+N by omega] at heq
  by_contra! hn
  have hh := Nat.mul_le_mul_left (2^(12+N)) hn
  have hp := Nat.odd_iff.mp (ho (12+N))
  have hb' := Nat.odd_iff.mp (ho 0)
  have hs' : 2 ≤ 2^(12+N) := (show 2^1 ≤ 2^(12+N) from
    Nat.pow_le_pow_right (by decide) (by omega))
  have hr' : 2 ≤ 2^(12+N)*x 0 := by
    exact Nat.le_trans hs' (Nat.le_mul_of_pos_right _ (by omega))
  rw [show 2^(12+N)*(2*2)*x (13+N) = 4*(2^(12+N)*x (13+N)) by ring] at heq
  omega

end FormalDerivativeCollatz.Coupling
