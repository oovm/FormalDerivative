import FormalDerivativeCollatz.TriadicPhases

/-! For reduced odd denominators, bounded observations at infinitely
many levels characterize the powers of three. At a non-return level
on such a ray the endpoint grows at least exponentially in the depth. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem shortcut_unit_of_odd_step {j n : ℕ} (h : 0 < oddSteps j n) :
    shortcut^[j] n % 3 ≠ 0 := by
  induction j with
  | zero => simp [oddSteps] at h
  | succ j ih =>
    rw [oddSteps_succ] at h
    rw [iterate_succ_apply']
    have ht := twice_shortcut (shortcut^[j] n)
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[j] n) with he|he <;> rw [he] at ht
    · rw [he] at h
      have := ih (by omega)
      omega
    · omega

private theorem exponents_ordered {y z s t : ℕ} (hy : y%3 ≠ 0)
    (he : 3^s*y = 3^t*z) : t ≤ s := by
  by_contra! h
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ t by omega)
  rw [ha,add_assoc,pow_add,mul_assoc] at he
  have hx := Nat.eq_of_mul_eq_mul_left (show 0 < 3^s by positivity) he
  rw [pow_add,pow_one,mul_assoc] at hx
  omega

theorem triadic_zero_discrepancy {j n r y : ℕ} (hy : y%3 ≠ 0)
    (he : 3^oddSteps j n*y = 3^r*shortcut^[j] n) :
    shortcut^[j] n = y ∧ oddSteps j n = r := by
  have hl := exponents_ordered hy he
  have hu : oddSteps j n ≤ r := by
    by_cases hp : 0 < oddSteps j n
    · exact exponents_ordered (shortcut_unit_of_odd_step hp) he.symm
    omega
  have ho : oddSteps j n = r := by omega
  rw [ho] at he
  exact ⟨(Nat.eq_of_mul_eq_mul_left (by positivity) he).symm,ho⟩

theorem triadic_nonreturn_growth {j r y : ℕ} (hy : y%3 ≠ 0)
    (hs : 3^(r+1) ≤ 2^j*y) (hj : r+2 ≤ j)
    (hm : ¬ ReturnRemainder r (2^j*y % 3^(r+1))) :
    let d := 3^(r+1)
    let n := dyadicPrefix ((y:ℝ)/↑(d:ℕ)) j
    2^j ≤ clearingCost 1 (r+1) * (2*d*shortcut^[j] n)^2 * d := by
  have h := rational_endpoint_growth (y := y) (r := r+1) (j := j)
    (by decide : Odd 1) (by simpa using hs) (by decide : 1+3 ≤ 3^2)
  simp only [mul_one] at h
  rcases h with he|he
  · exact (hm ((triadic_return_iff hj).mp (triadic_zero_discrepancy hy he))).elim
  · exact he

theorem bounded_prefix_forces_ternary {d y : ℕ} (hd : Odd d) (hc : Nat.Coprime d y)
    (h : ∃ B : ℕ, ∀ N : ℕ, ∃ j ≥ N,
      shortcut^[j] (dyadicPrefix ((y:ℝ)/d) j) ≤ B) (hy : 0 < y) :
    ∃ r : ℕ, d = 3^r := by
  obtain ⟨B,hB⟩ := h
  let e := d+3
  have he : d+3 ≤ 3^e := (Nat.lt_pow_self (by decide : 1 < 3)).le
  obtain ⟨j,hj,hj'⟩ := hB (d+(2*d*B)^e*d)
  have hp : j < 2^j := Nat.lt_pow_self (by decide)
  have hs : d ≤ 2^j*y := le_trans (by omega : d ≤ 2^j) (Nat.le_mul_of_pos_right _ hy)
  have hh := rational_endpoint_growth (j := j) (r := 0) (y := y) hd (by simpa using hs) he
  simp only [pow_zero,one_mul,clearingCost] at hh
  rcases hh with heq|hg
  · have hdiv := hc.dvd_of_dvd_mul_right (Dvd.intro _ heq.symm)
    obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdiv
    exact ⟨r,hr⟩
  · have := hg.trans (Nat.mul_le_mul_right d (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left (2*d) hj') e))
    omega

theorem bounded_prefix_iff_ternary {d y : ℕ} (hd : Odd d) (hc : Nat.Coprime d y)
    (hy : 0 < y) :
    (∃ B : ℕ, ∀ N : ℕ, ∃ j ≥ N, shortcut^[j] (dyadicPrefix ((y:ℝ)/d) j) ≤ B) ↔
      ∃ r : ℕ, d = 3^r := by
  refine ⟨fun h => bounded_prefix_forces_ternary hd hc h hy,?_⟩
  rintro ⟨r,rfl⟩
  cases r with
  | zero =>
    refine ⟨y,fun N => ⟨N,le_rfl,?_⟩⟩
    rw [prefix_nat_fraction,pow_zero,Nat.div_one,shortcut_even_run]
  | succ r =>
    have hu : y%3 ≠ 0 := by
      intro h
      have hh := Nat.dvd_gcd (dvd_pow_self 3 (by omega : r+1 ≠ 0))
        (Nat.dvd_of_mod_eq_zero h)
      rw [hc.gcd_eq_one] at hh
      omega
    obtain ⟨H,_,h⟩ := triadic_consecutive_returns hu r
    refine ⟨y,fun N => ⟨H+2*3^r*N+r+0,?_,(h N 0 (by decide)).1.le⟩⟩
    have := Nat.le_mul_of_pos_left N (show 0 < 2*3^r by positivity)
    omega

end FormalDerivativeCollatz
