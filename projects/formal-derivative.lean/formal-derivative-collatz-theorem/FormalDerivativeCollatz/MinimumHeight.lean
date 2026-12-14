import FormalDerivativeCollatz.MinimumWindow

/-! Use the same quotient on both sides of the point where the
first trajectory reaches its minimum. No limit estimates are used. -/
namespace FormalDerivativeCollatz
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {x y a b : ℕ → ℕ}

theorem prefix_input_bound (hx : ∀ j, 2^(a j) * x (j+1) = 3*x j+1) (l : ℕ) :
    3^l * x 0 ≤ 2^(∑ j ∈ range l, a j) * x l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,pow_add (2:ℕ),mul_assoc _ (2 ^ a l),hx l,pow_succ']
    linarith [Nat.zero_le (2^(∑ j ∈ range l, a j))]

theorem minimum_quotient_bound {p q l x y m d : ℕ}
    (hx : 3^l * x ≤ 2^p * m) (hd : 0 < d)
    (he : y = x + 2^(p+q)*d) :
    (2^q * 3^l * x)^2 * d ≤ (m*y)^2 := by
  have h : 2^q * 3^l * x * d ≤ m * y := by
    calc
      _ = (3^l*x)*(2^q*d) := by ring
      _ ≤ (2^p*m)*(2^q*d) := Nat.mul_le_mul_right _ hx
      _ = m*(2^(p+q)*d) := by rw [pow_add]; ring
      _ ≤ m*y := Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ (2^q * 3^l * x)^2 * d^2 := Nat.mul_le_mul_left _ (by nlinarith)
    _ = (2^q * 3^l * x * d)^2 := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left h 2

theorem shared_minimum_window
    (hx : ∀ j, 2^(a j) * x (j+1) = 3*x j+1)
    (hy : ∀ j, 2^(b j) * y (j+1) = 3*y j+1)
    (k l h : ℕ) (hbefore : ∀ j < k, a j = b j) (hne : x 0 ≠ y 0)
    (hafter : ∀ j < l+h, a (k+1+j) = b (k+1+j))
    (hlt : x (k+1) < y (k+1)) :
    let p := ∑ j ∈ range l, a (k+1+j)
    let q := ∑ j ∈ range h, a (k+1+(l+j))
    2^(a k) * x (k+1) ≠ 2^(b k) * y (k+1) ∧
    2^(a k) * x (k+1) ≡ 2^(b k) * y (k+1) [MOD 3^(k+1)] ∧
    ∃ d : ℕ, 0 < d ∧ y (k+1) = x (k+1) + 2^(p+q)*d ∧
      (2^q * 3^l * x (k+1))^2 * d ≤ (x (k+1+l)*y (k+1))^2 := by
  have hx' : ∀ j, 2^a (k+1+j) * x (k+1+(j+1)) = 3*x (k+1+j)+1 :=
    fun j => by simpa only [Nat.add_assoc] using hx (k+1+j)
  have hy' : ∀ j, 2^b (k+1+j) * y (k+1+(j+1)) = 3*y (k+1+j)+1 :=
    fun j => by simpa only [Nat.add_assoc] using hy (k+1+j)
  obtain ⟨hn,hm⟩ := ternary_before_change hx hy k hbefore hne
  obtain ⟨d,hd,he⟩ := binary_after_change
    (x := fun j => x (k+1+j)) (y := fun j => y (k+1+j))
    (a := fun j => a (k+1+j)) (b := fun j => b (k+1+j)) hx' hy' (l+h) hafter hlt
  rw [sum_range_add] at he
  have hb := prefix_input_bound (x := fun j => x (k+1+j)) (a := fun j => a (k+1+j)) hx' l
  exact ⟨hn,hm,d,hd,he,minimum_quotient_bound hb hd he⟩

end FormalDerivativeCollatz
