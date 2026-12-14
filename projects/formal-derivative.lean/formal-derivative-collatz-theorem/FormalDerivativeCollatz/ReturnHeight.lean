import FormalDerivativeCollatz.MarkedPrefix

/-! A bound for every returning input, without a lower bound for a linear form in logarithms. -/
namespace FormalDerivativeCollatz
set_option autoImplicit false

theorem word_offset_upper (w : List ℕ) : weight w ≤ 3^w.length * 2^w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [weight_cons, List.length_cons, List.sum_cons, pow_add (2 : ℕ), pow_succ (3 : ℕ)]
    have h := Nat.mul_le_mul_left (2^a) ih
    have h' := Nat.mul_le_mul_left (3^w.length)
      (Nat.succ_le_of_lt (show 0 < (2:ℕ)^a * 2^w.sum from by positivity))
    have hpos : 0 ≤ (3:ℕ)^w.length * (2^a * 2^w.sum) := Nat.zero_le _
    linarith only [h,h',hpos]

theorem prefix_division_upper (x a : ℕ → ℕ)
    (h : ∀ i, 2^a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i)) (r : ℕ) :
    2^(branchBlock a 0 r).sum * x r ≤ 4^r * x 0 := by
  induction r with
  | zero => simp [branchBlock]
  | succ r ih =>
    obtain ⟨k,hk⟩ := ho r
    have hs : 3*x r+1 ≤ 4*x r := by omega
    rw [branchBlock_snoc, List.sum_append, List.sum_singleton, Nat.zero_add,
      pow_add, mul_assoc, h r, pow_succ']
    calc
      _ ≤ 2^(branchBlock a 0 r).sum * (4*x r) := Nat.mul_le_mul_left _ hs
      _ = 4 * (2^(branchBlock a 0 r).sum * x r) := by ac_rfl
      _ ≤ 4 * (4^r * x 0) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

/-- The return need not be primitive; the starting point need not be minimal. -/
theorem return_height (x a : ℕ → ℕ)
    (h : ∀ i, 2^a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {r : ℕ} (hr : 0 < r) (hc : x r = x 0) : x 0 ≤ 12^r := by
  have he (i n : ℕ) : iterate (branchBlock a i n) (x i) = x (i+n) := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [branchBlock, iterate_cons, ← h i, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
        ih, show i+1+n = i+(n+1) by omega]
  have hu := prefix_division_upper x a h ho r
  rw [hc] at hu
  obtain ⟨k,hk⟩ := ho 0
  have hp : 0 < x 0 := by omega
  have hs := Nat.le_of_mul_le_mul_right hu hp
  have hf := iterate_mul_pow_sum _ _ (realizes_branchBlock x a h ho 0 r)
  rw [he, Nat.zero_add, hc, branchBlock_length] at hf
  have hb : 0 < weight (branchBlock a 0 r) := by
    cases r with
    | zero => omega
    | succ t => rw [branchBlock,weight_cons]; positivity
  have hg : 3^r < 2^(branchBlock a 0 r).sum := by
    by_contra! he'
    have := Nat.mul_le_mul_right (x 0) he'
    omega
  have hm := Nat.mul_le_mul_right (x 0) (Nat.succ_le_of_lt hg)
  rw [Nat.succ_mul] at hm
  have hw := word_offset_upper (branchBlock a 0 r)
  rw [branchBlock_length] at hw
  calc
    x 0 ≤ weight (branchBlock a 0 r) := by omega
    _ ≤ 3^r * 2^(branchBlock a 0 r).sum := hw
    _ ≤ 3^r * 4^r := Nat.mul_le_mul_left _ hs
    _ = 12^r := by rw [← mul_pow]; norm_num

end FormalDerivativeCollatz
