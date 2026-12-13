import FormalDerivativeRiemann.DedekindSampleProduct
import Mathlib.Data.Nat.Choose.Factorization

/-!
# 在每个大素数处逐位提升多项式取值的整除关系
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem exists_simple_digit {p : ℕ} (hp : p.Prime) (a b : ℤ) (hb : ¬ (p:ℤ) ∣ b) :
    ∃ t : ℕ, t < p ∧ (p:ℤ) ∣ a + b * t := by
  let _ : Fact p.Prime := ⟨hp⟩
  let z : ZMod p := -(a:ZMod p) / (b:ZMod p)
  have hn : (b:ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
  refine ⟨z.val,z.val_lt,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_zmod_val,show (b:ZMod p)*z = -(a:ZMod p) from mul_div_cancel₀ _ hn,
    add_neg_cancel]

theorem exists_simple_lift {P : ℤ[X]} {p e k : ℕ} (hp : p.Prime)
    (hs : SimpleValuePrime P p) (he : 0 < e) (hk : k < p^e)
    (hv : ((p^e:ℕ):ℤ) ∣ P.eval (k:ℤ)) :
    ∃ y : ℕ, y < p^(e+1) ∧ ((p^(e+1):ℕ):ℤ) ∣ P.eval (y:ℤ) ∧ y % p^e = k := by
  rw [Nat.cast_pow] at hv
  have hd := dvd_pow_self (p:ℤ) he.ne'
  obtain ⟨q,hq⟩ := hv
  obtain ⟨t,ht,hu⟩ := exists_simple_digit hp q (P.derivative.eval (k:ℤ))
    (hs k (hd.trans ⟨q,hq⟩))
  refine ⟨k + p^e*t,?_,?_,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]⟩
  · rw [pow_succ]
    have h₁ := Nat.mul_le_mul_left (p^e) ht
    rw [Nat.mul_succ] at h₁
    omega
  · obtain ⟨z,hz⟩ := P.binomExpansion (k:ℤ) ((p:ℤ)^e*t)
    rw [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,hz,hq,pow_succ]
    rw [show (p:ℤ)^e*q + P.derivative.eval (k:ℤ)*((p:ℤ)^e*t) =
      (p:ℤ)^e*(q + P.derivative.eval (k:ℤ)*t) by ring]
    refine dvd_add (mul_dvd_mul_left _ hu) (dvd_mul_of_dvd_right ?_ _)
    rw [sq]
    exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd _)

end FormalDerivativeRiemann.Dedekind
