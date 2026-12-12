import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic

/-! Two rational Mordell equations controlled by the cubic Fermat theorem. -/
namespace FormalDerivative.Szpiro.FermatSix

theorem positive {u v : ℚ} (h : u^3 - v^2 = 432) : u^3 = 1728 := by
  have hu : u ≠ 0 := by
    intro he
    rw [he] at h
    nlinarith [sq_nonneg v]
  have he : (36+v)^3 + (36-v)^3 = (6*u)^3 := by
    linear_combination -216 * h
  have hf := fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree
  by_cases ha : 36+v = 0
  · rw [show v = -36 by linarith] at h
    linarith
  by_cases hb : 36-v = 0
  · rw [show v = 36 by linarith] at h
    linarith
  exact (hf _ _ _ ha hb (mul_ne_zero (by norm_num) hu) he).elim

private theorem no_root (x : ℚ) : x^3 - 12*x^2 + 64 ≠ 0 := by
  intro h
  have hn : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have he : x.num^3 - 12*x.num^2*(x.den:ℤ) + 64*(x.den:ℤ)^3 = 0 := by
    have h' : (x.num:ℚ)^3 - 12*(x.num:ℚ)^2*x.den + 64*(x.den:ℚ)^3 = 0 := by
      have hnum := (div_eq_iff hn).mp x.num_div_den
      rw [hnum]
      linear_combination (x.den:ℚ)^3 * h
    exact_mod_cast h'
  have mod7 : ∀ a b : ZMod 7, a^3 - 12*a^2*b + 64*b^3 = 0 → a = 0 ∧ b = 0 := by
    decide
  have hm := congrArg (Int.castRingHom (ZMod 7)) he
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,Int.coe_castRingHom] at hm
  obtain ⟨ha,hb⟩ := mod7 _ _ hm
  obtain ⟨a,b,hab⟩ := x.isCoprime_num_den
  have hc := congrArg (Int.castRingHom (ZMod 7)) hab
  simp only [map_add,map_mul,map_one,Int.coe_castRingHom,ha,hb,mul_zero,add_zero] at hc
  exact (by decide : (0 : ZMod 7) ≠ 1) hc

/-- The degree-three map sends a putative nonzero abscissa to the first
equation. Its remaining fibre has no rational point. -/
theorem negative {u v : ℚ} (h : u^3 - v^2 = -16) : u = 0 := by
  by_contra hu
  let a := (u^3+64)/u^2
  let b := v*(u^3-128)/u^3
  have he : a^3 - b^2 = 432 := by
    unfold a b
    field_simp
    linear_combination (u^3-128)^2 * h
  have ha : a = 12 := by
    have hp := positive he
    have hs : 0 < a^2 + 12*a + 144 := by nlinarith [sq_nonneg (a+6)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (show (a-12)*(a^2+12*a+144) = 0 by linear_combination hp)).resolve_right hs.ne')
  have hx := (div_eq_iff (pow_ne_zero 2 hu)).mp ha
  exact no_root u (by linarith)

end FormalDerivative.Szpiro.FermatSix
