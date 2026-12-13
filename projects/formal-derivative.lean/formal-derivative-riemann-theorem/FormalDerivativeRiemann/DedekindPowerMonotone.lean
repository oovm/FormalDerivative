import FormalDerivativeRiemann.DedekindPairLogWeight

/-! Raising a prime ideal power to a further positive power preserves
its base ideal and hence its logarithmic weight. Distinct summands remain
distinct, even at ramified rational primes. -/

namespace FormalDerivativeRiemann.Dedekind
open NumberField Finset Ideal
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]

private theorem powerNorm_sum (n : ℕ) [Fintype {x : PowerIndex K // powerNorm K x = n}] :
    ‖normMangoldt K n‖ =
      ∑ x : {x : PowerIndex K // powerNorm K x = n}, Real.log (absNorm x.val.1.val) := by
  apply Complex.ofReal_injective
  rw [normMangoldt_real,Complex.ofReal_sum]
  change (∑' x : {x : PowerIndex K // powerNorm K x = n},
    Complex.log (absNorm x.val.1.val)) = _
  rw [tsum_fintype]
  exact sum_congr rfl fun x _ => by rw [Complex.ofReal_log (Nat.cast_nonneg _),Complex.ofReal_natCast]

theorem normMangoldt_power_mono (n : ℕ) {k : ℕ} (hk : 0 < k) :
    ‖normMangoldt K n‖ ≤ ‖normMangoldt K (n^k)‖ := by
  let A := {x : PowerIndex K // powerNorm K x = n}
  let B := {x : PowerIndex K // powerNorm K x = n^k}
  let _ : Finite A := powerNorm_finite K n
  let _ : Finite B := powerNorm_finite K (n^k)
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  let f : A → B := fun x => ⟨(x.val.1,(x.val.2+1)*k-1),by
    have hx := x.property
    simp only [powerNorm, map_pow] at hx ⊢
    rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hk),pow_mul,hx]⟩
  have hi : Function.Injective f := fun x y h =>
    powerNorm_fst_injective K n (congrArg (fun z : B => z.val.1) h)
  rw [powerNorm_sum K n,powerNorm_sum K (n^k)]
  let w := fun y : B => Real.log (absNorm y.val.1.val)
  have he : ∑ x : A, w (f x) = ∑ y ∈ univ.image f, w y :=
    (sum_image hi.injOn).symm
  refine he.le.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
  exact fun y _ _ => Real.log_nonneg (by exact_mod_cast (prime_norm_gt_one K y.val.1).le)

end FormalDerivativeRiemann.Dedekind
