import FormalDerivativeCollatz.BoundaryLinear
import FormalDerivativeCollatz.UnitRelay
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! Every unit target has a preimage strictly inside the dyadic dilates of
any prescribed interval. The exponent of three counts actual inverse steps. -/

namespace FormalDerivativeCollatz

open Real Function
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem dyadic_ternary_log_bracket {l u : ℝ} (h : l < u) :
    ∃ q i j : ℕ, l < (j:ℝ)*log 2 - (i:ℝ)*log 2 - (q:ℝ)*log 3 ∧
      (j:ℝ)*log 2 - (i:ℝ)*log 2 - (q:ℝ)*log 3 < u := by
  let _ : Fact (0 < log 2) := ⟨log_pos (by norm_num)⟩
  have hi : Irrational (-log 3 / log 2) := by
    rw [neg_div, ← inv_div]
    exact irrational_log_two_over_three.inv.neg
  have hd : DenseRange (fun q : ℕ => q • ((-log 3 : ℝ) : AddCircle (log 2))) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr hi)
  have hd' : Dense {x : ℝ | ∃ q : ℕ, q • ((-log 3 : ℝ) : AddCircle (log 2)) =
      (x : AddCircle (log 2))} :=
    QuotientAddGroup.dense_preimage_mk.mpr hd
  obtain ⟨x,⟨q,hq⟩,hx,hx'⟩ := hd'.exists_between h
  have hz : ((x - q • (-log 3) : ℝ) : AddCircle (log 2)) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_nsmul,hq,sub_self]
  obtain ⟨z,hz'⟩ := (AddCircle.coe_eq_zero_iff (log 2)).mp hz
  have he : ((z.toNat:ℝ) - ((-z).toNat:ℝ)) = z := by
    exact_mod_cast (show (z.toNat:ℤ) - ((-z).toNat:ℤ) = z by omega)
  rw [zsmul_eq_mul,nsmul_eq_mul,← he,sub_mul] at hz'
  exact ⟨q,(-z).toNat,z.toNat,by linarith,by linarith⟩

theorem dyadic_ternary_bracket {a b y : ℕ} (ha : 0 < a) (hab : a < b) (hy : 0 < y) :
    ∃ q i j : ℕ, 2^i * 3^q * a < 2^j*y ∧ 2^j*y < 2^i * 3^q * b := by
  have hb := ha.trans hab
  have hl : log (a:ℝ) - log y < log (b:ℝ) - log y :=
    by linarith [log_lt_log (show (0:ℝ) < a by positivity) (show (a:ℝ) < b by exact_mod_cast hab)]
  obtain ⟨q,i,j,h₁,h₂⟩ := dyadic_ternary_log_bracket hl
  have aux (x : ℕ) (hx : 0 < x) :
      log ((2:ℝ)^i*3^q*x) = i*log 2 + q*log 3 + log x := by
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow]
  have mid : log ((2:ℝ)^j*y) = j*log 2 + log y := by
    rw [log_mul (by positivity) (by positivity),log_pow]
  refine ⟨q,i,j,?_,?_⟩
  · have : (2:ℝ)^i*3^q*a < (2:ℝ)^j*y := by
      rw [← log_lt_log_iff (by positivity) (by positivity),aux a ha,mid]
      linarith
    exact_mod_cast this
  · have : (2:ℝ)^j*y < (2:ℝ)^i*3^q*b := by
      rw [← log_lt_log_iff (by positivity) (by positivity),aux b hb,mid]
      linarith
    exact_mod_cast this

theorem unit_inside_dyadic_interval {a b y : ℕ} (ha : 0 < a) (hab : a < b)
    (hy : y%3 ≠ 0) :
    ∃ k z d : ℕ, 2^k*a < z ∧ z < 2^k*b ∧ z%3 ≠ 0 ∧ ordinary^[d] z = y := by
  obtain ⟨q,i,j,hl,hu⟩ := dyadic_ternary_bracket ha hab (show 0 < y by omega)
  have hj : (2^j*y)%3 ≠ 0 := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with h|h
    · have := Nat.prime_three.dvd_of_dvd_pow h
      omega
    · exact hy (Nat.mod_eq_zero_of_dvd h)
  obtain ⟨S,hS⟩ := iterated_unit_relay
  obtain ⟨z,hz⟩ := hS q _ hj
  refine ⟨S*q+i,z,j+(S+1)*q,?_,?_,hz.unit,?_⟩
  · have hp : 0 < z := by have := hz.unit; omega
    have hle := Nat.mul_le_mul_left (2^(S*q)) (show 2^i*3^q*a ≤ 2^j*y-1 by omega)
    have hw : 3^q*(2^(S*q+i)*a) ≤ 3^q*(z-1) := by
      convert hle.trans hz.lower using 1
      rw [pow_add]; ac_rfl
    have := Nat.le_of_mul_le_mul_left hw (by positivity)
    omega
  · have hw : 3^q*z < 3^q*(2^(S*q+i)*b) := by
      apply hz.upper.trans_lt
      convert Nat.mul_lt_mul_of_pos_left hu (show 0 < 2^(S*q) by positivity) using 1
      rw [pow_add]; ac_rfl
    exact Nat.lt_of_mul_lt_mul_left hw
  · rw [iterate_add_apply,hz.endpoint,ordinary_even_run]

end FormalDerivativeCollatz
