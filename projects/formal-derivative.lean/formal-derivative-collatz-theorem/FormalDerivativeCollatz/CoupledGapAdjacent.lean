import FormalDerivativeCollatz.CoupledGapTriple

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- At two adjacent odd inputs the only equal-derivative pair is
    the ordered swap (2,1) versus (1,2). Its output gap is again two. -/
theorem gap_adjacent_step {u p q x y a b c d : ℕ}
    (hs : c+d = a+b) (hb : 0 < b) (hd : 0 < d) (hc : 0 < c) (hu : 0 < a)
    (hx : Odd x) (hy : Odd y)
    (h₁ : 2^a*p = 3*u+1) (h₂ : 2^b*x = 3*p+1)
    (g₁ : 2^c*q = 3*(u+2)+1) (g₂ : 2^d*y = 3*q+1) :
    a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 2 ∧ y = x+2 := by
  obtain ⟨hl,hlo,hhi⟩ := gap_pair_round rfl hs hb hd rfl h₁ h₂ g₁ g₂
  have he := gap_pair_affine h₁ h₂
  have hf := gap_pair_affine g₁ g₂
  rw [hs] at hf
  have hne : x ≠ y := by
    intro hh
    rw [← hh] at hf
    have hp : 2^a = 2^c+18 := by omega
    have ha2 : 2 ≤ a := by
      by_contra! hlt
      have hh : 2^a ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show a ≤ 1 by omega)
      linarith only [hp,hh,Nat.zero_le (2^c)]
    have hc' : c = 1 := by
      by_contra hn
      obtain ⟨i,hi⟩ := pow_dvd_pow (2:ℕ) ha2
      obtain ⟨j,hj⟩ := pow_dvd_pow (2:ℕ) (show 2 ≤ c by omega)
      rw [hi,hj] at hp
      norm_num at hp
      omega
    rw [hc'] at hp
    rcases lt_or_ge a 5 with ha|ha
    · have hh : 2^a ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 4 by omega)
      linarith only [hp,hh]
    have hh : 32 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    linarith only [hp,hh]
  have hx' := Nat.odd_iff.mp hx
  have hy' := Nat.odd_iff.mp hy
  have hm := Nat.mul_le_mul_left (2^(a+b)) (show 2 ≤ y-x by omega)
  have ht : a+b ≤ 3 := by
    by_contra! hn
    have : 16 ≤ 2^(a+b) := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    omega
  have ha : a ≤ 2 := by omega
  have hcc : c ≤ 2 := by omega
  have hbb : b ≤ 2 := by omega
  interval_cases a <;> interval_cases c <;> interval_cases b <;>
    norm_num at he hf <;> omega

/-- Synchronizing adjacent positive odd inputs forces a power of
    eight in the translated lower entrance, even for varying totals. -/
theorem gap_adjacent_depth {x y a b : ℕ → ℕ}
    (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (g : ∀ t, 2^b t*y (t+1) = 3*y t+1)
    (hx : ∀ t, Odd (x t)) (hy : ∀ t, Odd (y t))
    (i r : ℕ) (he : y i = x i+2)
    (hs : ∀ k < r, b (i+2*k)+b (i+2*k+1) = a (i+2*k)+a (i+2*k+1)) :
    2*8^r ∣ x i+7 ∧ y (i+2*r) = x (i+2*r)+2 := by
  induction r generalizing i with
  | zero =>
    have := Nat.odd_iff.mp (hx i)
    simp only [pow_zero,mul_one,mul_zero,add_zero]
    exact ⟨by omega,he⟩
  | succ r ih =>
    have h0 := hs 0 (by omega)
    simp only [mul_zero,add_zero] at h0
    have hg := g i
    rw [he] at hg
    obtain ⟨hu,hv,_,_,he'⟩ := gap_adjacent_step h0
      (shortcut_odd_run (hx _) (h (i+1)) (hx _)).1
      (shortcut_odd_run (hy _) (g (i+1)) (hy _)).1
      (shortcut_odd_run (hy _) (g i) (hy _)).1
      (shortcut_odd_run (hx _) (h i) (hx _)).1 (hx _) (hy _)
      (h i) (h (i+1)) hg (g (i+1))
    obtain ⟨hd,hr⟩ := ih (i+2) he'
      (fun k hk => by rw [show i+2+2*k = i+2*(k+1) by omega]; exact hs (k+1) (by omega))
    have hw := gap_pair_affine (h i) (h (i+1))
    rw [hu,hv] at hw
    change 8*x (i+2) = 9*x i+3+4 at hw
    have hm : 8*(x (i+2)+7) = 9*(x i+7) := by omega
    refine ⟨?_,by rwa [show i+2*r.succ = i+2+2*r by omega]⟩
    apply (((by decide : Nat.Coprime 2 9).mul_left
      ((by decide : Nat.Coprime 8 9).pow_left (r+1)))).dvd_of_dvd_mul_left
    rw [← hm,pow_succ' 8 r,show 2*(8*8^r) = 8*(2*8^r) by ring]
    exact Nat.mul_dvd_mul_left _ hd

end FormalDerivativeCollatz.Coupling
