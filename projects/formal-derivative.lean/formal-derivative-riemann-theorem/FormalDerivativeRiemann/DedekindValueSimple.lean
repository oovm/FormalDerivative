import FormalDerivativeRiemann.DedekindValueAccounting
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# 固定整多项式的导数在大素数的每个根处非零
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

def SimpleValuePrime (P : ℤ[X]) (p : ℕ) : Prop :=
  ∀ x : ℤ, (p:ℤ) ∣ P.eval x → ¬ (p:ℤ) ∣ P.derivative.eval x

theorem exists_value_bezout {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P) :
    ∃ A B : ℤ[X], ∃ d : ℤ, d ≠ 0 ∧ P * A + P.derivative * B = C d := by
  have hc := ((hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi).separable
  change IsCoprime (P.map (algebraMap ℤ ℚ)) (derivative (P.map (algebraMap ℤ ℚ))) at hc
  rw [derivative_map] at hc
  have hn := Polynomial.resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
    natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
    Polynomial.resultant_map_map] at hn
  have hp : P.natDegree ≠ 0 := by
    intro hz
    exact hi.not_isUnit (eq_one_of_monic_natDegree_zero hm hz ▸ isUnit_one)
  obtain ⟨A,B,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant P P.derivative le_rfl le_rfl
    (Or.inl hp)
  exact ⟨A,B,_,fun h => hn (by rw [h,map_zero]),he⟩

theorem eventually_simpleValuePrime {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P) :
    ∀ᶠ p : ℕ in atTop, SimpleValuePrime P p := by
  obtain ⟨A,B,d,hd,he⟩ := exists_value_bezout hm hi
  filter_upwards [eventually_gt_atTop d.natAbs] with p hp
  intro x hx hy
  have h := congrArg (Polynomial.eval x) he
  rw [eval_add,eval_mul,eval_mul,eval_C] at h
  have hv := Int.natAbs_dvd_natAbs.mpr
    (show (p:ℤ) ∣ d by rw [← h]; exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _))
  rw [Int.natAbs_natCast] at hv
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hv)

/-- 两个模 p² 的根若模 p 相等，差商必须再含一个 p。 -/
theorem square_root_congr {P : ℤ[X]} {p : ℕ} (hp : p.Prime) (hs : SimpleValuePrime P p)
    {x y : ℤ} (hx : (p:ℤ)^2 ∣ P.eval x) (hy : (p:ℤ)^2 ∣ P.eval y)
    (he : (p:ℤ) ∣ y-x) : (p:ℤ)^2 ∣ y-x := by
  obtain ⟨z,hz⟩ := he
  have hxy : y = x + (p:ℤ)*z := by linear_combination hz
  obtain ⟨k,hk⟩ := P.binomExpansion x ((p:ℤ)*z)
  rw [hxy,hk] at hy
  have hh := (dvd_add_left (show (p:ℤ)^2 ∣ k * ((p:ℤ)*z)^2 by
    rw [mul_pow]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)).mp hy
  have hr := (dvd_add_right hx).mp hh
  rw [sq,show P.derivative.eval x * ((p:ℤ)*z) = p * (P.derivative.eval x * z) by ring] at hr
  have hd := (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)).mp hr
  have h := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd
  have hw := h.resolve_left (hs x ((dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)).trans hx))
  rw [hz,sq]
  exact mul_dvd_mul_left _ hw

end FormalDerivativeRiemann.Dedekind
