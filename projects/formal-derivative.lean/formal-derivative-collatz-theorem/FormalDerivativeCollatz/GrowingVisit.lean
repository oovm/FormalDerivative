import FormalDerivativeCollatz.FirstVisitPower

/-! The same height and first-visit constraints are compatible with
another q strictly growing odd steps. No infinite failure is claimed. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 900000

theorem growing_band_seed {q : ℕ} (hq : 150 ≤ q) :
    ∃ m : ℕ, 6^q ≤ m ∧ 2*m < 3*6^q ∧ Odd m ∧ m%3 ≠ 0 ∧ 2^(2*q+1) ∣ m+1 := by
  have hsmall (k : ℕ) (hk : 7 ≤ k) : 12*4^k < 6^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rw [pow_succ,pow_succ,← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right ih (by positivity)).trans_le
        (Nat.mul_le_mul_left _ (by decide))
  let M := 3*2^(2*q+1)
  have hM : 0 < M := by unfold M; positivity
  have hms : 2*M < 6^q := by
    unfold M
    rw [pow_succ,pow_mul]
    have hh : (2:ℕ)* (3*((2^2)^q*2)) = 12*4^q := by ring
    rw [hh]
    exact hsmall q (by omega)
  let u := 6^q/M+1
  have he : M*u = 6^q/M*M+M := by unfold u; ring
  have hb := Nat.mod_add_div (6^q) M
  rw [mul_comm M (6^q/M)] at hb
  have := Nat.mod_lt (6^q) hM
  have ht : M*u-1+1 = M*u := by omega
  have hd : 2^(2*q+1) ∣ M*u := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have heven : 2 ∣ M*u := dvd_trans (dvd_pow_self _ (by omega : 2*q+1 ≠ 0)) hd
  have hthree : 3 ∣ M*u := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact ⟨M*u-1,by omega,by omega,Nat.odd_iff.mpr (by omega),by omega,by rw [ht]; exact hd⟩

theorem growing_prefix_of_dvd {x a : ℕ → ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {R : ℕ} (hd : 2^(R+1) ∣ x 0+1) :
    ∀ i < R, a i = 1 ∧ x i < x (i+1) := by
  have aux (i : ℕ) (hi : i ≤ R) : 2^(R-i+1) ∣ x i+1 := by
    induction i with
    | zero => simpa using hd
    | succ i ih =>
      have hh := ih (by omega)
      have hv : 4 ∣ x i+1 := dvd_trans (pow_dvd_pow (2:ℕ)
        (show 2 ≤ R-i+1 by omega)) hh
      have ha := (shortcut_odd_run (ho i) (h i) (ho _)).1
      have he := h i
      have h1 : a i = 1 := by
        by_contra hne
        have hw : 4 ∣ 3*x i+1 := by
          rw [← he]
          exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) (show 2 ≤ a i by omega)) _
        omega
      rw [h1,pow_one] at he
      have hu := dvd_mul_of_dvd_right hh 3
      rw [show 3*(x i+1) = 2*(x (i+1)+1) by omega,pow_succ'] at hu
      rw [show R-(i+1)+1 = R-i by omega]
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hu
  intro i hi
  have hv : 4 ∣ x i+1 := dvd_trans (pow_dvd_pow (2:ℕ)
    (show 2 ≤ R-i+1 by omega)) (aux i hi.le)
  have ha := (shortcut_odd_run (ho i) (h i) (ho _)).1
  have he := h i
  have h1 : a i = 1 := by
    by_contra hne
    have hw : 4 ∣ 3*x i+1 := by
      rw [← he]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) (show 2 ≤ a i by omega)) _
    omega
  rw [h1,pow_one] at he
  exact ⟨h1,by omega⟩

theorem growing_after_first_visit {q : ℕ} (hq : RotationDenominator q) (hq' : 150 ≤ q) :
    ∃ x a : ℕ → ℕ, (∀ i, 2^a i*x (i+1) = 3*x i+1) ∧ (∀ i, Odd (x i)) ∧
      6^q ≤ x 0 ∧ 2*x 0 < 3*6^q ∧ x 0%3 ≠ 0 ∧
      (∀ k < 2*q, a k = 1 ∧ x k < x (k+1)) ∧
      ∃ i < q, DyadicSection (x i) ∧ (∀ j < i, ¬ DyadicSection (x j)) ∧
        (x i:ℝ)^((4:ℝ)/5) < x 0 ∧ ∀ j < q, x (i+j) < x (i+j+1) := by
  obtain ⟨m,hm,hb,ho,hu,hd⟩ := growing_band_seed hq'
  obtain ⟨x,a,hx,h,ho'⟩ := odd_orbit_exists ho
  subst m
  have hg := growing_prefix_of_dvd h ho' hd
  have hl (i : ℕ) (hi : i < q) : x 0 ≤ x i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (ih (by omega)).trans (hg i (by omega)).2.le
  have hsq : q^2 ≤ 6^q := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := q)).le 2).trans ?_
    rw [← pow_mul,mul_comm q 2,pow_mul]
    exact Nat.pow_le_pow_left (by decide) q
  obtain ⟨i,hi,hs,hsize,hfirst⟩ := short_first_dyadic_visit h ho' hq hq' hu hb
    (fun j hj => hsq.trans (hm.trans (hl j hj)))
  exact ⟨x,a,h,ho',hm,hb,hu,hg,i,hi,hs,hfirst,
    (short_visit_power_gap hq' hsize).trans_le (by exact_mod_cast hm),
    fun j hj => (hg (i+j) (by omega)).2⟩

end FormalDerivativeCollatz
