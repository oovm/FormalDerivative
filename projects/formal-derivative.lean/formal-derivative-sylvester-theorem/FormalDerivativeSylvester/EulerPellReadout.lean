import FormalDerivativeSylvester.EulerPellDescent

/-!
# Two terms of the Pell coordinates modulo the square of the base

Keeping the multiplier 3 avoids dividing in a residue ring. Only the
application at a prime base greater than three cancels this multiplier.
-/

namespace FormalDerivativeSylvester.EulerSupplier

theorem pell_readout {s t m : ℕ} (ht : s+1 = t) (hm : m ∣ t^2) (n : ℕ) :
    3 * ((pellPair s n).1 : ZMod m) =
      (-1)^n * (2*(n : ZMod m)+1) * (3-2*n*(n+1)*t) ∧
    3 * ((pellPair s n).2 : ZMod m) =
      (-1)^n * (3-6*(n : ZMod m)*(n+1)*t) := by
  have hz : (t : ZMod m)^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact hm
  have hs : (s : ZMod m) = t-1 := by
    rw [← ht, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  induction n with
  | zero => simp [pellPair]
  | succ n ih =>
    obtain ⟨hx,hy⟩ := ih
    rw [pell_step]
    push_cast
    rw [hs, pow_succ (-1 : ZMod m) n]
    constructor
    · linear_combination (2*((t : ZMod m)-1)+1)*hx + (2*((t : ZMod m)-1))*hy -
        8*(-1 : ZMod m)^n*n*(n+1)*(n+2)*hz
    · linear_combination 2*((t : ZMod m)-1+1)*hx + (2*((t : ZMod m)-1)+1)*hy -
        8*(-1 : ZMod m)^n*n*(n+1)*(n+2)*hz

theorem pell_index_dvd {s t n : ℕ} (ht : s+1 = t) (hp : t.Prime) (h5 : 5 ≤ t)
    (hd : t ∣ (pellPair s n).1) : t ∣ 2*n+1 := by
  let : Fact t.Prime := ⟨hp⟩
  have h := (pell_readout ht (dvd_pow_self t (by decide : 2 ≠ 0)) n).1
  have h3 : (3 : ZMod t) ≠ 0 := by
    have hn : ¬ t ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
    simpa using (mt (ZMod.natCast_eq_zero_iff 3 t).mp hn)
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, mul_zero,
    (ZMod.natCast_eq_zero_iff t t).mpr (dvd_refl _), mul_zero, sub_zero] at h
  have he := (mul_eq_zero.mp h.symm).resolve_right h3
  have hn := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact hn

theorem pell_first_exact {s t h : ℕ} (ht : s+1 = t) (h5 : 5 ≤ t)
    (hh : 2*h+1 = t) : ¬ t^2 ∣ (pellPair s h).1 := by
  intro hd
  have he := (pell_readout ht (dvd_refl (t^2)) h).1
  have hcast : 2*(h : ZMod (t^2))+1 = t := by simpa using congrArg (fun a : ℕ => (a : ZMod (t^2))) hh
  have hz : (t : ZMod (t^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, mul_zero, hcast, mul_assoc] at he
  have hu : (t : ZMod (t^2)) * (3-2*h*(h+1)*t) = t*3 := by
    linear_combination -2*(h : ZMod (t^2))*(h+1)*hz
  rw [hu] at he
  have hc : (t : ZMod (t^2))*3 = 0 := by
    apply (IsUnit.mul_right_inj (isUnit_one.neg.pow h)).mp
    rw [mul_zero]
    exact he.symm
  have hdiv : t^2 ∣ t*3 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hc)
  rw [sq] at hdiv
  have := Nat.le_of_dvd (by decide : 0 < 3) (Nat.dvd_of_mul_dvd_mul_left (by omega) hdiv)
  omega

end FormalDerivativeSylvester.EulerSupplier
