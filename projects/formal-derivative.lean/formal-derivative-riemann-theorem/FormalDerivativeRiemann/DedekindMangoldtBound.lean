import FormalDerivativeRiemann.DedekindHeatMellin

/-!
# 每个绝对范数的全部素理想幂只占用一个有理素数的局部次数
-/

namespace FormalDerivativeRiemann.Dedekind

open ArithmeticFunction NumberField Ideal Finset Complex Filter Topology Asymptotics MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem base_dvd_powerNorm (x : PowerIndex K) : rationalBase x.1 ∣ powerNorm K x := by
  have : x.1.val.IsPrime := isPrime_of_prime x.1.property
  rw [powerNorm, map_pow, ← rationalBase_pow, ← pow_mul]
  exact dvd_pow_self _ (Nat.mul_pos (x.1.val.inertiaDeg_pos ℤ) (Nat.succ_pos _)).ne'

theorem base_eq_of_powerNorm {x y : PowerIndex K} (h : powerNorm K x = powerNorm K y) :
    rationalBase x.1 = rationalBase y.1 := by
  have hd := base_dvd_powerNorm K x
  rw [h, powerNorm, map_pow, ← rationalBase_pow, ← pow_mul] at hd
  exact (Nat.prime_dvd_prime_iff_eq (rationalBase_prime x.1) (rationalBase_prime y.1)).mp
    ((rationalBase_prime x.1).dvd_of_dvd_pow hd)

theorem powerNorm_fst_injective (n : ℕ) :
    Function.Injective (fun x : {x : PowerIndex K // powerNorm K x = n} => x.val.1) := by
  rintro ⟨⟨P,i⟩,hi⟩ ⟨⟨Q,j⟩,hj⟩ (h : P = Q)
  subst Q
  have he := hi.trans hj.symm
  simp only [powerNorm, map_pow] at he
  obtain rfl := Nat.succ.inj ((pow_right_strictMono₀ (prime_norm_gt_one K P)).injective he)
  rfl

theorem normMangoldt_le_vonMangoldt (n : ℕ) :
    ‖normMangoldt K n‖ ≤ (Module.finrank ℚ K : ℝ) * vonMangoldt n := by
  let X := {x : PowerIndex K // powerNorm K x = n}
  let _ : Finite X := powerNorm_finite K n
  let _ := Fintype.ofFinite X
  let f (x : X) := x.val.1
  change ‖∑' x : X, Complex.log (absNorm (f x).val)‖ ≤ _
  rw [tsum_fintype]
  rcases isEmpty_or_nonempty X with he | hy
  · rw [Finset.sum_of_isEmpty, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg
  let y : X := Classical.choice hy
  have hp := rationalBase_prime (f y)
  have hy' : vonMangoldt n = Real.log (rationalBase (f y)) := by
    have : (f y).val.IsPrime := isPrime_of_prime (f y).property
    have hpw : absNorm ((f y).val ^ (y.val.2+1)) = n := y.property
    rw [map_pow, ← rationalBase_pow, ← pow_mul] at hpw
    rw [← hpw, vonMangoldt_apply_pow
      (Nat.mul_pos ((f y).val.inertiaDeg_pos ℤ) (Nat.succ_pos _)).ne', vonMangoldt_apply_prime hp]
  have hh : ∀ P ∈ univ.image f, rationalBase P = rationalBase (f y) := by
    intro P hP
    obtain ⟨x,_,rfl⟩ := mem_image.mp hP
    exact base_eq_of_powerNorm K (x.property.trans y.property.symm)
  refine (norm_sum_le _ _).trans ?_
  have hm := local_log_mass_le (univ.image f) hp hh
  rw [sum_image (powerNorm_fst_injective K n).injOn] at hm
  rw [hy']
  refine le_trans ?_ hm
  refine sum_le_sum fun x _ => ?_
  have hl : 0 ≤ Real.log (absNorm (f x).val) :=
    Real.log_nonneg (by exact_mod_cast (prime_norm_gt_one K (f x)).le)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _),
    Complex.norm_real, Real.norm_of_nonneg hl]

theorem normMangoldt_le_log (n : ℕ) :
    ‖normMangoldt K n‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log n :=
  (normMangoldt_le_vonMangoldt K n).trans (mul_le_mul_of_nonneg_left
    (vonMangoldt_le_log (n := n)) (Nat.cast_nonneg _))

end FormalDerivativeRiemann.Dedekind
