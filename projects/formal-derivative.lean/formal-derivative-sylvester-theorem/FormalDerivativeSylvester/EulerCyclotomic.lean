import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID

/-!
# The Eisenstein factor of an exceptional return

If m² + m + 1 = pʲ and j is prime to six, the element m - ω has a
j-th root in the Eisenstein integers. We retain both integral coordinates.
-/

namespace FormalDerivativeSylvester.EulerSupplier
open NumberField IsCyclotomicExtension.Rat.Three

namespace Eisenstein

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
variable {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
local notation "w" => hζ.toInteger

private theorem coords (x : 𝓞 K) : ∃ a b : ℤ, x = a + b * w := by
  have hx : x ∈ Algebra.adjoin ℤ ({w} : Set (𝓞 K)) := by
    rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ]
    trivial
  have hw : w ^ 2 = -w - 1 := eta_sq hζ
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a+c, b+d, by push_cast; ring⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    refine ⟨a*c-b*d, a*d+b*c-b*d, ?_⟩
    push_cast
    linear_combination (b : 𝓞 K) * d * hw

omit [IsCyclotomicExtension {3} ℚ K] in
private theorem coords_zero {a b : ℤ} (he : (a : 𝓞 K) + b*w = 0) :
    a = 0 ∧ b = 0 := by
  have hw : w ^ 2 = -w - 1 := eta_sq hζ
  have h : (a : 𝓞 K)^2 - a*b + (b : 𝓞 K)^2 = 0 := by
    linear_combination ((a : 𝓞 K) - b - b*w) * he + (b : 𝓞 K)^2 * hw
  have h' : a^2 - a*b + b^2 = 0 := by exact_mod_cast h
  constructor <;> nlinarith [sq_nonneg (a-b)]

include hζ in
private theorem unit_six (u : (𝓞 K)ˣ) : (u : 𝓞 K)^6 = 1 := by
  have hw : w ^ 3 = 1 := hζ.toInteger_cube_eq_one
  have hu := IsCyclotomicExtension.Rat.Three.Units.mem hζ u
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  have hw6 : w ^ 6 = 1 := by rw [show 6 = 3*2 by decide, pow_mul, hw, one_pow]
  have hw2 : (w^2)^6 = 1 := by rw [← pow_mul, mul_comm 2, pow_mul, hw6, one_pow]
  have hn : ∀ z : 𝓞 K, (-z)^6 = z^6 := fun z => Even.neg_pow (by decide) z
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val, coe_eta, hn,
      one_pow, hw6, hw2]


private theorem sixth {R : Type*} [CommRing R] {x : R} (hx : x^6 = 1)
    {j : ℕ} (hj : j % 6 = 1 ∨ j % 6 = 5) : (x^j)^j = x := by
  have he : j*j % 6 = 1 := by rw [Nat.mul_mod]; rcases hj with h | h <;> rw [h]
  rw [← pow_mul, ← Nat.mod_add_div (j*j) 6, pow_add, pow_mul, hx, one_pow, mul_one, he, pow_one]

attribute [local instance] IsCyclotomicExtension.Rat.three_pid in
private theorem root {m p j : ℕ} (hc : Nat.Coprime (p^j) 3)
    (he : p^j = m*m+m+1) (hj : j % 6 = 1 ∨ j % 6 = 5) :
    ∃ x : 𝓞 K, x^j = (m : 𝓞 K) - w := by
  have hw : w ^ 2 = -w - 1 := eta_sq hζ
  have he' : ((m : 𝓞 K)-w) * (m+1+w) = (p : 𝓞 K)^j := by
    rw [← Nat.cast_pow, he]
    push_cast
    linear_combination -hw
  have h3 : IsCoprime ((p : 𝓞 K)^j) 3 := by
    simpa using hc.isCoprime.map (Int.castRingHom (𝓞 K))
  have hcop : IsCoprime ((m : 𝓞 K)-w) (m+1+w) := by
    rw [← he'] at h3
    obtain ⟨r, s, hrs⟩ := h3
    refine ⟨r*(m+1+w)+s*(2*w+1), -s*(2*w+1), ?_⟩
    linear_combination hrs - 4*s*hw
  obtain ⟨d, u, hd⟩ := exists_associated_pow_of_mul_eq_pow' hcop he'
  exact ⟨d * (u : 𝓞 K)^j, by rw [mul_pow, sixth (unit_six hζ u) hj, hd]⟩

omit [IsCyclotomicExtension {3} ℚ K] [NumberField K] in
private theorem evaluate {a b : ℤ} (j : ℕ) :
    ∃ A B : ℤ, ((a : 𝓞 K) + b*w)^j = A + B*w ∧
      A^2-A*B+B^2 = (a^2-a*b+b^2)^j ∧ b ∣ B := by
  have hw : w ^ 2 = -w - 1 := eta_sq hζ
  induction j with
  | zero => exact ⟨1, 0, by simp, by simp, dvd_zero _⟩
  | succ j ih =>
    obtain ⟨A, B, hx, hn, hd⟩ := ih
    refine ⟨A*a-B*b, A*b+B*a-B*b, ?_, ?_, ?_⟩
    · rw [pow_succ, hx]
      push_cast
      linear_combination (B : 𝓞 K) * b * hw
    · rw [pow_succ _ j, ← hn]
      ring
    · exact dvd_sub (dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left hd _)) (dvd_mul_left _ _)

include hζ in
private theorem real_part {a m c : ℤ} (hd : (a : 𝓞 K) ∣ (m : 𝓞 K) + c*w) :
    a ∣ m := by
  obtain ⟨x, hx⟩ := hd
  obtain ⟨u,v,rfl⟩ := coords hζ x
  have he : ((↑(m-a*u) : 𝓞 K) + ↑(c-a*v) * w) = 0 := by
    push_cast
    linear_combination hx
  exact ⟨u, sub_eq_zero.mp (coords_zero hζ he).1⟩

include hζ in
private theorem coordinate {a b m : ℤ} {j : ℕ}
    (hx : ((a : 𝓞 K) + b*w)^j = m - w) (hj : j % 6 = 1 ∨ j % 6 = 5) :
    a ∣ m ∨ a-b ∣ m := by
  have hw : w^3 = 1 := hζ.toInteger_cube_eq_one
  rcases hj with h | h
  · have hjw : w^j = w := by
      obtain ⟨k,hk⟩ : ∃ k, j = 3*k+1 := ⟨j / 3, by omega⟩
      rw [hk, pow_add, pow_mul, hw, one_pow, one_mul, pow_one]
    have hd := sub_dvd_pow_sub_pow ((a : 𝓞 K) + b*w) (b*w) j
    left
    apply real_part hζ (c := -1-b^j)
    rw [add_sub_cancel_right, hx, mul_pow, hjw] at hd
    push_cast
    convert hd using 1
    ring
  · have hjw : (1+w)^j = -w := by
      have hw2 : w^2 = -w-1 := eta_sq hζ
      have he : 1+w = -w^2 := by rw [hw2]; ring
      obtain ⟨k,hk⟩ : ∃ k, 2*j = 3*k+1 := ⟨2*j / 3, by omega⟩
      have ho : Odd j := ⟨j/2, by omega⟩
      rw [he, ho.neg_pow, ← pow_mul, hk, pow_add, pow_mul, hw, one_pow, one_mul, pow_one]
    have hd := sub_dvd_pow_sub_pow ((a : 𝓞 K) + b*w) (b*(1+w)) j
    right
    apply real_part hζ (c := -1+b^j)
    rw [hx, mul_pow, hjw] at hd
    push_cast
    convert hd using 1 <;> ring

include hζ in
private theorem small {m p j : ℕ} (hc : Nat.Coprime (p^j) 3)
    (he : p^j = m*m+m+1) (hj : j % 6 = 1 ∨ j % 6 = 5)
    (hg : Nat.Coprime m (p-1)) (hp : 1 < p) : p ≤ 3 := by
  obtain ⟨x, hx⟩ := root hζ hc he hj
  obtain ⟨a,b,rfl⟩ := coords hζ x
  obtain ⟨A,B,hab,hn,hd⟩ := evaluate hζ (a := a) (b := b) j
  have hz : ((↑(A-m) : 𝓞 K) + ↑(B+1) * w) = 0 := by
    push_cast
    linear_combination hx - hab
  obtain ⟨ha,hb⟩ := coords_zero hζ hz
  rw [show A = (m : ℤ) by omega, show B = -1 by omega] at hn
  have hb1 : b=1 ∨ b= -1 := by
    rw [show B = -1 by omega, dvd_neg] at hd
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
  have hp' : a^2-a*b+b^2 = (p : ℤ) := by
    apply (show Odd j from ⟨j/2, by omega⟩).pow_injective
    dsimp only
    rw [← hn, ← Nat.cast_pow p j, he]
    push_cast
    ring
  have hd' : ∀ d : ℤ, d ∣ (m : ℤ) → d ∣ (p : ℤ)-1 → d=1 ∨ d= -1 := by
    intro d h1 h2
    have hg' : IsCoprime (m : ℤ) ((p : ℤ)-1) := by
      simpa [Nat.cast_sub hp.le] using hg.isCoprime
    exact Int.isUnit_iff.mp (hg'.isUnit_of_dvd' h1 h2)
  have hx' : ((a : 𝓞 K) + b*w)^j = ((m : ℤ) : 𝓞 K) - w := by simpa using hx
  rcases coordinate hζ hx' hj with ha' | ha'
  · have hu := hd' a ha' (by use a-b; rw [← hp']; rcases hb1 with rfl | rfl <;> ring)
    rcases hu with rfl | rfl <;> rcases hb1 with rfl | rfl <;> norm_num at hp' <;> omega
  · have hu := hd' (a-b) ha' (by use a; rw [← hp']; rcases hb1 with rfl | rfl <;> ring)
    rcases hu with hu | hu <;> rcases hb1 with hb1 | hb1 <;>
      rw [show a = (a-b)+b by ring, hu, hb1] at hp' <;> norm_num at hp' <;> omega

end Eisenstein

set_option backward.isDefEq.respectTransparency false in
/-- An exceptional norm with exponent prime to six cannot be coprime
to the preceding integer at its base. No primality of m is required. -/
theorem eisenstein_obstruction {m p j : ℕ} (hc : Nat.Coprime (p^j) 3)
    (he : p^j = m*m+m+1) (hj : j % 6 = 1 ∨ j % 6 = 5)
    (hg : Nat.Coprime m (p-1)) (hp : 1 < p) : p ≤ 3 := by
    let K := CyclotomicField 3 ℚ
    let hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
    have : NumberField K := IsCyclotomicExtension.numberField {3} ℚ K
    exact Eisenstein.small hζ hc he hj hg hp

end FormalDerivativeSylvester.EulerSupplier
