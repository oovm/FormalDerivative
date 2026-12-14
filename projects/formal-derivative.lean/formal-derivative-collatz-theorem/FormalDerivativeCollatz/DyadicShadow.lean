import FormalDerivativeCollatz.DyadicSection

/-! The positive low part follows the very same odd branches until
it can reach the high part. All bounds are uniform in the exponents. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 950000

private theorem low_part_step {u k d a y : ℕ} (hd : 0 < d)
    (hs : 4*d < 2^k) (he : 2^a*y = 3*(u*2^k+d)+1) :
    ∃ l e, k = l+a ∧ 0 < e ∧ 2^a*e = 3*d+1 ∧ y = 3*u*2^l+e := by
  have ha : a ≤ k := by
    by_contra! hgt
    have hdiv : 2^k ∣ 3*d+1 := by
      have h₁ : 2^k ∣ 2^a*y := dvd_mul_of_dvd_left (pow_dvd_pow 2 hgt.le) _
      rw [he,show 3*(u*2^k+d)+1 = 3*u*2^k+(3*d+1) by ring] at h₁
      exact (Nat.dvd_add_right (dvd_mul_left _ _)).mp h₁
    have := Nat.le_of_dvd (by omega : 0 < 3*d+1) hdiv
    omega
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le ha
  rw [hl,pow_add,show 3*(u*(2^a*2^l)+d)+1 = 2^a*(3*u*2^l)+(3*d+1) by ring] at he
  have hdiv : 2^a ∣ 3*d+1 :=
    (Nat.dvd_add_right (dvd_mul_right _ _)).mp (he ▸ dvd_mul_right _ _)
  obtain ⟨e,he'⟩ := hdiv
  refine ⟨l,e,hl.trans (Nat.add_comm _ _),?_,he'.symm,?_⟩
  · exact Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at he'; omega)
  · rw [he',← Nat.mul_add] at he
    exact Nat.eq_of_mul_eq_mul_left (by positivity) he

theorem dyadic_low_shadow {x a : ℕ → ℕ} (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    {k d A R : ℕ} (hx : x 0 = 2^k+d) (hd : 0 < d) (hA : 0 < A)
    (hs : 4^R*A*d < 2^k) {r : ℕ} (hr : r ≤ R) :
    ∃ l e, k = l+(∑ j ∈ range r, a j) ∧ 0 < e ∧ 4^(R-r)*A*e < 2^l ∧
      x r = 3^r*2^l+e ∧ 2^(∑ j ∈ range r, a j)*e ≤ 4^r*d := by
  induction r with
  | zero => exact ⟨k,d,by simp,hd,by simpa using hs,by simpa using hx,by simp⟩
  | succ r ih =>
    obtain ⟨l,e,hk,he,hu,hy,hb⟩ := ih (by omega)
    have hh := h r
    rw [hy] at hh
    have hr' : R-r = R-(r+1)+1 := by omega
    rw [hr',pow_succ,mul_assoc,mul_assoc] at hu
    have hw : 4*e < 2^l := by
      have h₁ : e ≤ A*e := Nat.le_mul_of_pos_left _ hA
      exact ((Nat.mul_le_mul_left 4 h₁).trans (Nat.le_mul_of_pos_left _ (by positivity))).trans_lt hu
    obtain ⟨m,f,hl,hf,hfe,hy'⟩ := low_part_step he hw hh
    refine ⟨m,f,by rw [sum_range_succ]; omega,hf,?_,by rw [pow_succ']; exact hy',?_⟩
    · apply Nat.lt_of_mul_lt_mul_left (a := 2^a r)
      calc
        _ = 4^(R-(r+1))*(A*(2^a r*f)) := by ac_rfl
        _ ≤ 4^(R-(r+1))*(A*(4*e)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = 4^(R-(r+1))*(4*(A*e)) := by ac_rfl
        _ < 2^a r*2^m := by rw [← pow_add,add_comm (a r),← hl]; exact hu
    · rw [sum_range_succ,pow_add,mul_assoc,hfe,pow_succ']
      calc
        _ ≤ 2^(∑ j ∈ range r, a j)*(4*e) := Nat.mul_le_mul_left _ (by omega)
        _ = 4*(2^(∑ j ∈ range r, a j)*e) := by ac_rfl
        _ ≤ _ := by rw [mul_assoc 4]; exact Nat.mul_le_mul_left 4 hb

theorem dyadic_shadow_gap {r l e : ℕ} (hr : 0 < r) (he : e < 2^l) :
    let n := 3^r*2^l+e
    dyadicBase n = dyadicBase (3^r)*2^l ∧
    2^l ≤ n-dyadicBase n := by
  have hd := dyadic_bounds (show 0 < (3:ℕ)^r by positivity)
  have hne : dyadicBase (3^r) ≠ 3^r := by
    intro hh
    have hdiv : 3 ∣ dyadicBase (3^r) := hh.symm ▸ dvd_pow_self 3 hr.ne'
    exact (by decide : ¬ 3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow hdiv)
  have hl : (dyadicBase (3^r)+1)*2^l ≤ 3^r*2^l :=
    Nat.mul_le_mul_right _ (by omega)
  have hu : (3^r+1)*2^l ≤ (2*dyadicBase (3^r))*2^l :=
    Nat.mul_le_mul_right _ hd.2
  rw [add_mul,one_mul] at hl hu
  have hb : Nat.log 2 (3^r*2^l+e) = Nat.log 2 (3^r)+l := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_add]
      unfold dyadicBase at hl
      omega
    · rw [pow_succ',pow_add,← mul_assoc]
      unfold dyadicBase at hu
      omega
  dsimp only
  unfold dyadicBase
  rw [hb,pow_add]
  unfold dyadicBase at hl
  exact ⟨rfl,by omega⟩

theorem dyadic_section_no_short_return (R : ℕ) :
    ∃ B : ℕ, ∀ x a : ℕ → ℕ, (∀ i, 2^a i*x (i+1) = 3*x i+1) →
      B ≤ x 0 → DyadicSection (x 0) → ∀ r, 0 < r → r ≤ R → ¬ DyadicSection (x r) := by
  obtain ⟨q,hq,hqr⟩ := rotation_denominators_unbounded (12*3^R)
  let A := 2^q*q^2
  have hp := hqr.pos
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨p,hu,hpr⟩ := rotation_denominators_unbounded (12*(4^R*A))
  have hq' : 6 < q := by have : 0 < (3:ℕ)^R := by positivity
                         omega
  have hp' : 6 < p := by have : 0 < 4^R*A := by positivity
                         omega
  refine ⟨max 2 (2^p*p^2),fun x a h hx hs r hr hr' hy => ?_⟩
  let k := Nat.log 2 (x 0)
  let d := x 0 - 2^k
  have hxx : 2 ≤ x 0 := by omega
  have he : x 0 = 2^k+d := (Nat.add_sub_of_le (dyadic_bounds (by omega : 0 < x 0)).1).symm
  have hd : 0 < d := by
    have hk : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hxx)
    have := Nat.odd_iff.mp hs.1
    have hv := Nat.even_iff.mp ((show Even 2 by decide).pow_of_ne_zero (show k ≠ 0 by omega))
    omega
  have hsmall : 4^R*A*d < 2^k := by
    have hh : p*d < 12*2^k := hs.2.2 p hp' hpr (by omega)
    apply Nat.lt_of_mul_lt_mul_left (a := 12)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right d hu.le).trans_lt hh
  obtain ⟨l,e,_,he',hbound,hy',_⟩ := dyadic_low_shadow h he hd hA hsmall hr'
  have heA : A*e < 2^l := by
    rw [mul_assoc] at hbound
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt hbound
  have hle : e < 2^l := (Nat.le_mul_of_pos_left _ hA).trans_lt heA
  have hxl : 2^l ≤ x r := by
    rw [hy']
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)
  have hlarge : A ≤ x r := (Nat.le_mul_of_pos_right _ he').trans (heA.le.trans hxl)
  have hsmall' := hy.2.2 q hq' hqr hlarge
  rw [hy'] at hsmall'
  obtain ⟨hb,hj⟩ := dyadic_shadow_gap hr hle
  have hf := (Nat.mul_le_mul_left q hj).trans_lt hsmall'
  rw [hb,← mul_assoc] at hf
  have hm := Nat.lt_of_mul_lt_mul_right hf
  have hh := (dyadic_bounds (show 0 < (3:ℕ)^r by positivity)).1.trans
    (Nat.pow_le_pow_right (by decide) hr')
  exact hq.not_ge (hm.le.trans (Nat.mul_le_mul_left _ hh))

end FormalDerivativeCollatz
