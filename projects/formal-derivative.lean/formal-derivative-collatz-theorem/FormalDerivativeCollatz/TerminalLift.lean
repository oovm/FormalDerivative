import FormalDerivativeCollatz.OddEndpoint
import FormalDerivativeCollatz.CompanionSwap
import FormalDerivativeCollatz.TernaryTarget

/-! After any finite odd word, a single further odd step can reach
a prescribed unit, even with a ternary constraint on the original input. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 900000

def terminalMark (w : List ℕ) : ℕ := 3 * weight w + 2^w.sum

theorem terminal_affine (w : List ℕ) (b n : ℕ) :
    affineNum (w ++ [b]) n = terminalMark w + 3^(w.length+1)*n := by
  unfold affineNum terminalMark
  rw [swap_weight_append]
  simp only [List.length_append,List.length_singleton,weight_cons,weight_nil,
    List.length_nil,pow_zero,pow_one]
  ring

theorem terminal_step_iff {w : List ℕ} (hw : ∀ a ∈ w, 0 < a)
    {b n y : ℕ} (hb : 0 < b) (hy : Odd y) :
    (Odd n ∧ Realizes (w ++ [b]) n ∧ iterate (w ++ [b]) n = y) ↔
    2^(w.sum+b)*y = terminalMark w + 3^(w.length+1)*n := by
  have hp : ∀ a ∈ w ++ [b], 0 < a := by
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact hw _ ha
    · rwa [List.mem_singleton.mp ha]
  have hs : (w ++ [b]).sum = w.sum+b := by simp
  rw [← terminal_affine w b n,← hs]
  constructor
  · rintro ⟨_,hr,rfl⟩
    exact iterate_mul_pow_sum _ _ hr
  · intro he
    obtain ⟨hn,hr⟩ := (odd_affine_endpoint_iff hp).mp ⟨y,hy,he.symm⟩
    refine ⟨hn,hr,?_⟩
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) ((iterate_mul_pow_sum _ _ hr).trans he.symm)

theorem terminal_lift {w : List ℕ} (hw : ∀ a ∈ w, 0 < a)
    {y : ℕ} (hy : Odd y) (hu : y%3 ≠ 0) (r z B : ℕ) :
    ∃ n b : ℕ, B < n ∧ B < b ∧ n ≡ z [MOD 3^r] ∧ Odd n ∧
      Realizes (w ++ [b]) n ∧ iterate (w ++ [b]) n = y := by
  let c := terminalMark w + 3^(w.length+1)*z
  have hc : c%3 ≠ 0 := by
    have h : ¬ 3 ∣ 2^w.sum := fun hd => by
      have := Nat.prime_three.dvd_of_dvd_pow hd
      omega
    unfold c terminalMark
    rw [pow_succ' 3, mul_assoc]
    omega
  obtain ⟨k,t,ht,he⟩ := hit_ternary_target hu hc (w.length+1+r)
    (2^(w.sum+B)*y+B+1)
  have hh : w.sum+B < k := by
    have hl := Nat.le_mul_of_pos_left t (show 0 < 3^(w.length+1+r) by positivity)
    by_contra! h
    have := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    omega
  let n := z+3^r*t
  have hn : B < n := by
    have := Nat.le_mul_of_pos_left t (show 0 < 3^r by positivity)
    unfold n; omega
  refine ⟨n,k-w.sum,hn,by omega,?_,?_⟩
  · simp [n,Nat.ModEq]
  · apply (terminal_step_iff hw (by omega) hy).mpr
    rw [Nat.add_sub_of_le (by omega : w.sum ≤ k),he,pow_add 3 (w.length+1)]
    unfold c n
    ring

end FormalDerivativeCollatz
