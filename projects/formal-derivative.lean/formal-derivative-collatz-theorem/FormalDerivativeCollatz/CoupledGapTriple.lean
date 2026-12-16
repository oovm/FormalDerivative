import FormalDerivativeCollatz.CoupledGapRound

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- No nonconstant three-term progression consists of powers of two. -/
theorem gap_power_progression {a b c : ℕ} (he : 2^a+2^c = 2*2^b) :
    a = b ∧ b = c := by
  have aux {i k : ℕ} (h : 2^i+2^k = 2*2^b) : i ≤ b := by
    by_contra! hn
    have hh : 2*2^b ≤ 2^i := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) hn
    have hp := Nat.two_pow_pos k
    omega
  have ha := aux he
  have hc := aux (show 2^c+2^a = 2*2^b by omega)
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hq := Nat.pow_le_pow_right (by decide : 0 < 2) hc
  exact ⟨Nat.pow_right_injective (by decide : 1 < 2) (by omega : 2^a = 2^b),
    Nat.pow_right_injective (by decide : 1 < 2) (by omega : 2^b = 2^c)⟩

/-- Equal input spacings and a common total exponent force all
    three ordered pairs, and preserve the arithmetic progression. -/
theorem gap_three_step {u v w p q r x y z a b c d e f : ℕ}
    (hle : u ≤ v) (hap : u+w = 2*v)
    (hs : c+d = a+b) (ht : e+f = a+b)
    (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h₁ : 2^a*p = 3*u+1) (h₂ : 2^b*x = 3*p+1)
    (g₁ : 2^c*q = 3*v+1) (g₂ : 2^d*y = 3*q+1)
    (k₁ : 2^e*r = 3*w+1) (k₂ : 2^f*z = 3*r+1) :
    x ≤ y ∧ x+z = 2*y ∧ a = c ∧ c = e ∧ b = d ∧ d = f := by
  obtain ⟨hl,hu⟩ := gap_pair_round rfl hs hb hd
    (show v = u+(v-u) by omega) h₁ h₂ g₁ g₂
  obtain ⟨hr,hv⟩ := gap_pair_round hs ht hd hf
    (show w = v+(v-u) by omega) g₁ g₂ k₁ k₂
  have he := gap_round_unique hu hv
  have hnew : x+z = 2*y := by omega
  have hx := gap_pair_affine h₁ h₂
  have hy := gap_pair_affine g₁ g₂
  have hz := gap_pair_affine k₁ k₂
  rw [hs] at hy
  rw [ht] at hz
  have hp : 2^a+2^e = 2*2^c := by
    have hm := congrArg (fun t : ℕ => 2^(a+b)*t) hnew
    change 2^(a+b)*(x+z) = 2^(a+b)*(2*y) at hm
    linarith only [hx,hy,hz,hm,hap]
  obtain ⟨hac,hce⟩ := gap_power_progression hp
  exact ⟨hl,hnew,hac,hce,by omega,by omega⟩

variable {x y z a b c : ℕ → ℕ}

/-- A finite common sequence of pair derivatives on three equally
    spaced odd inputs is already the full ordered valuation word. -/
theorem gap_three_word (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (g : ∀ t, 2^b t*y (t+1) = 3*y t+1) (f : ∀ t, 2^c t*z (t+1) = 3*z t+1)
    (hx : ∀ t, Odd (x t)) (hy : ∀ t, Odd (y t)) (hz : ∀ t, Odd (z t))
    (i n : ℕ) (hle : x i ≤ y i) (hap : x i+z i = 2*y i)
    (hs : ∀ t < n, b (i+2*t)+b (i+2*t+1) = a (i+2*t)+a (i+2*t+1))
    (ht : ∀ t < n, c (i+2*t)+c (i+2*t+1) = a (i+2*t)+a (i+2*t+1)) :
    branchBlock a i (2*n) = branchBlock b i (2*n) ∧
    branchBlock b i (2*n) = branchBlock c i (2*n) := by
  induction n generalizing i with
  | zero => simp [branchBlock]
  | succ n ih =>
    have hu := hs 0 (by omega)
    have hv := ht 0 (by omega)
    simp only [mul_zero,add_zero] at hu hv
    obtain ⟨hl,he,ha,hb,hc,hd⟩ := gap_three_step hle hap hu hv
      (shortcut_odd_run (hx _) (h (i+1)) (hx _)).1
      (shortcut_odd_run (hy _) (g (i+1)) (hy _)).1
      (shortcut_odd_run (hz _) (f (i+1)) (hz _)).1
      (h i) (h (i+1)) (g i) (g (i+1)) (f i) (f (i+1))
    have hw := ih (i+2) hl he
      (fun t htn => by rw [show i+2+2*t = i+2*(t+1) by omega]; exact hs (t+1) (by omega))
      (fun t htn => by rw [show i+2+2*t = i+2*(t+1) by omega]; exact ht (t+1) (by omega))
    rw [show 2*n.succ = 2*n+1+1 by omega]
    simp only [branchBlock,List.cons.injEq]
    exact ⟨⟨ha,hc,hw.1⟩,hb,hd,hw.2⟩

end FormalDerivativeCollatz.Coupling
