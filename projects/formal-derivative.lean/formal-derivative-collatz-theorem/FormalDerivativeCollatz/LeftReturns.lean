import FormalDerivativeCollatz.LeftSource

/-! A left limit of scaled preimages of y is already witnessed by
the canonical binary prefixes. The terminal value y is unique. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem LeftSource.returns {x : ℝ} {y : ℕ} (h : LeftSource x (fun z => z = y)) :
    LeftReturns x y := by
  obtain ⟨k,r,z,hz,he,hy⟩ := h
  have hx : 2^k*x = (z:ℝ)/↑(3^(r+1):ℕ) := by
    rw [eq_div_iff (by positivity),mul_comm]
    push_cast
    exact he
  obtain ⟨H,_,hh⟩ := triadic_consecutive_returns hz r
  intro ε hε J
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ) < 2)
  let l := J+K
  let j := H+2*3^r*l+r+0
  let n := dyadicPrefix x (j+k)
  have hj : J+K ≤ j := by
    have := Nat.le_mul_of_pos_left l (show 0 < 2*3^r by positivity)
    unfold j
    unfold l at *
    omega
  have hn : n = 2^j*z/3^(r+1) := by
    unfold n
    rw [← prefix_mul_pow,hx,prefix_nat_fraction]
  refine ⟨j+k,by omega,n,?_,?_,?_⟩
  · have hp := hK.trans_le (pow_le_pow_right₀ (by norm_num) (by omega : K ≤ j+k))
    rw [div_lt_iff₀ hε] at hp
    rw [lt_div_iff₀ (by positivity),sub_mul]
    have hf : 2^(j+k)*x < (n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  · have hne : ¬ 3^(r+1) ∣ 2^j*z := by
      intro hd
      have ht := (dvd_pow_self 3 (by omega : r+1 ≠ 0)).trans hd
      rcases Nat.prime_three.dvd_mul.mp ht with h₁|h₁
      · have := Nat.prime_three.dvd_of_dvd_pow h₁
        omega
      · exact hz (Nat.mod_eq_zero_of_dvd h₁)
    have hl : n * 3^(r+1) < 2^j*z := by
      rw [hn]
      exact lt_of_le_of_ne (Nat.div_mul_le_self _ _) (fun e =>
        hne ⟨2^j*z/3^(r+1),e.symm.trans (mul_comm _ _)⟩)
    rw [div_lt_iff₀ (by positivity),mul_comm x,pow_add,mul_assoc,hx,← mul_div_assoc,
      lt_div_iff₀ (by positivity)]
    exact_mod_cast hl
  · have hf : shortcut^[j] n = z := by
      unfold n
      rw [← prefix_mul_pow,hx]
      exact (hh l 0 (by decide)).1
    rw [add_comm j,iterate_add_apply,hf]
    exact hy

theorem left_returns_iff {x : ℝ} {y : ℕ} (hx : 0 < x) :
    LeftReturns x y ↔
      ∃ k r z : ℕ, z%3 ≠ 0 ∧ 3^(r+1)*(2^k*x) = z ∧ shortcut^[k] z = y :=
  ⟨fun h => h.source hx,LeftSource.returns⟩

private theorem exponent_eq {x : ℝ} {r s k z w : ℕ} (hz : z%3 ≠ 0) (hw : w%3 ≠ 0)
    (he : (3:ℝ)^r*x = z) (hf : (3:ℝ)^s*(2^k*x) = w) :
    w = 2^k*z := by
  have hp : (2^k*z)%3 ≠ 0 := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with h|h
    · have := Nat.prime_three.dvd_of_dvd_pow h
      omega
    · exact hz (Nat.mod_eq_zero_of_dvd h)
  have hh : 3^s*(2^k*z) = 3^r*w := by
    have hl : (3:ℝ)^s*(2^k*z) = 3^r*w := by rw [← he,← hf]; ring
    exact_mod_cast hl
  have aux {a b u v : ℕ} (hu : u%3 ≠ 0) (heq : 3^a*u = 3^b*v) : b ≤ a := by
    by_contra! h
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b by omega)
    rw [hd,add_assoc,pow_add,mul_assoc] at heq
    have ht := Nat.eq_of_mul_eq_mul_left (show 0 < 3^a by positivity) heq
    rw [pow_add,pow_one,mul_assoc] at ht
    omega
  have hs := le_antisymm (aux hw hh.symm) (aux hp hh)
  rw [hs] at hh
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) hh).symm

private theorem left_unique_ordered {x : ℝ} {y v k t r s z w : ℕ}
    (h : k ≤ t) (hz : z%3 ≠ 0) (hw : w%3 ≠ 0)
    (he : (3:ℝ)^r*(2^k*x) = z) (hf : (3:ℝ)^s*(2^t*x) = w)
    (hy : shortcut^[k] z = y) (hv : shortcut^[t] w = v) : y = v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm k,pow_add (2:ℝ),mul_assoc] at hf
  rw [exponent_eq hz hw he hf,iterate_add_apply,shortcut_even_run,hy] at hv
  exact hv

theorem LeftReturns.unique {x : ℝ} {y v : ℕ} (hx : 0 < x)
    (h : LeftReturns x y) (h' : LeftReturns x v) : y = v := by
  obtain ⟨k,r,z,hz,he,hy⟩ := (left_returns_iff hx).mp h
  obtain ⟨t,s,w,hw,hf,hv⟩ := (left_returns_iff hx).mp h'
  rcases le_total k t with hl|hl
  · exact left_unique_ordered hl hz hw he hf hy hv
  · exact (left_unique_ordered hl hw hz hf he hv hy).symm

end FormalDerivativeCollatz
