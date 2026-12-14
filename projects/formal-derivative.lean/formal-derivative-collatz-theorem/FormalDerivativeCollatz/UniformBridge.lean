import FormalDerivativeCollatz.TernaryTarget
import FormalDerivativeCollatz.PreimageInterval

/-! Keep the total number of even steps fixed. The position of a single
odd step can then realize any prescribed input class modulo a power of 3. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem bounded_ternary_representatives (r : ℕ) :
    ∃ J : ℕ, ∀ n : ℕ, n%3 ≠ 0 → ∃ j ≤ J, 2^j ≡ n [MOD 3^(r+1)] := by
  have aux (B : ℕ) : ∃ J : ℕ, ∀ n < B, n%3 ≠ 0 → ∃ j ≤ J, 2^j ≡ n [MOD 3^(r+1)] := by
    induction B with
    | zero => exact ⟨0,fun n hn => by omega⟩
    | succ B ih =>
      obtain ⟨J,hJ⟩ := ih
      by_cases h : B%3 = 0
      · exact ⟨J,fun n hn hu => hJ n (by omega) hu⟩
      obtain ⟨j,t,_,he⟩ := hit_ternary_target (y := 1) (by decide) h (r+1) 0
      rw [mul_one] at he
      refine ⟨max J j,fun n hn hu => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl|hlt
      · exact ⟨j,le_max_right _ _,by rw [Nat.ModEq,he,Nat.add_mul_mod_self_left]⟩
      obtain ⟨l,hl,hl'⟩ := hJ n hlt hu
      exact ⟨l,hl.trans (le_max_left _ _),hl'⟩
  obtain ⟨J,hJ⟩ := aux (3^(r+1))
  refine ⟨J,fun n hn => ?_⟩
  have hu : (n%3^(r+1))%3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd n (dvd_pow_self 3 (by omega : r+1 ≠ 0))]
    exact hn
  obtain ⟨j,hj,he⟩ := hJ _ (Nat.mod_lt n (by positivity)) hu
  exact ⟨j,hj,by simpa [Nat.ModEq] using he⟩

theorem one_odd_bridge {z y j H : ℕ} (hj : j < H) (he : 2^H*y = 2^j+3*z) :
    ordinary^[H+1] z = y ∧ ordinaryOdds (H+1) z = 1 := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hj.le
  have ha' : 0 < a := by omega
  rw [ha,pow_add,mul_assoc] at he
  have hd : 2^j ∣ 3*z := (Nat.dvd_add_right (dvd_refl _)).mp (he ▸ dvd_mul_right _ _)
  have hco : Nat.Coprime (2^j) 3 := (by decide : Nat.Coprime 2 3).pow_left j
  obtain ⟨x,rfl⟩ := hco.dvd_of_dvd_mul_left hd
  have hx : 2^a*y = 3*x+1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j)
    rw [he]
    ring
  have hdiv : 2 ∣ 3*x+1 := hx ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha'.ne') y
  have ho : x%2 = 1 := by omega
  have hf : ordinary x = 2^a*y := by simp [ordinary,ho,hx]
  rw [ha,add_assoc,ordinaryOdds_concat,even_run_count,ordinary_even_run,zero_add,
    add_comm j,iterate_add_apply,ordinary_even_run,iterate_succ_apply,hf,ordinary_even_run]
  rw [add_comm a,ordinaryOdds_concat,iterate_one,hf,even_run_count]
  simp [ordinaryOdds,ho]

theorem uniform_one_odd_bridge (r c : ℕ) :
    ∃ J : ℕ, ∀ H > J, 2^J+3*c ≤ 2^H → ∀ y : ℕ, y%3 ≠ 0 →
      ∃ t j : ℕ, j ≤ J ∧ 2^H*y = 2^j+3*(c+3^r*t) ∧
        ordinary^[H+1] (c+3^r*t) = y ∧ ordinaryOdds (H+1) (c+3^r*t) = 1 := by
  obtain ⟨J,hJ⟩ := bounded_ternary_representatives r
  refine ⟨J,fun H hH hsize y hy => ?_⟩
  have hl : 2^J+3*c ≤ 2^H*y := hsize.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hu : (2^H*y)%3 ≠ 0 := by
    intro hz
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz) with h|h
    · have := Nat.prime_three.dvd_of_dvd_pow h
      omega
    · exact hy (Nat.mod_eq_zero_of_dvd h)
  have hsub : 3*c ≤ 2^H*y := (Nat.le_add_left _ _).trans hl
  obtain ⟨j,hj,he⟩ := hJ (2^H*y-3*c) (by omega)
  have hj' := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (by omega : 2^j ≤ 2^H*y-3*c)).mp he
  rw [pow_succ',mul_assoc] at ht
  have h : 2^H*y = 2^j+3*(c+3^r*t) := by rw [mul_add 3 c]; omega
  exact ⟨t,j,hj,h,one_odd_bridge (hj.trans_lt hH) h⟩

end FormalDerivativeCollatz
