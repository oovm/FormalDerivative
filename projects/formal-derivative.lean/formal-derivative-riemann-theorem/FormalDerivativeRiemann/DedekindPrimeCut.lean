import FormalDerivativeRiemann.DedekindLocalMass

/-!
# 将按范数聚合的素理想权重恢复为截断的素理想和
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Ideal Finset
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 750000

variable (K : Type*) [Field K] [NumberField K]

theorem finite_prime_cut (n : ℕ) :
    {P : PrimeIdeal K | absNorm P.val ≤ n}.Finite := by
  let e (P : PrimeIdeal K) : (Ideal (𝓞 K))⁰ :=
    ⟨P.val, mem_nonZeroDivisors_of_ne_zero P.property.ne_zero⟩
  have hi : Function.Injective e := fun _ _ h =>
    Subtype.ext (congrArg (fun I : (Ideal (𝓞 K))⁰ => I.val) h)
  apply Set.Finite.of_finite_image (f := e) _ hi.injOn
  exact (Ring.HasFiniteQuotients.finite_absNorm_le₀ n).subset (by
    rintro _ ⟨P,hP,rfl⟩
    exact hP)

noncomputable def primeCut (n : ℕ) := (finite_prime_cut K n).toFinset

@[simp] theorem mem_primeCut (P : PrimeIdeal K) (n : ℕ) :
    P ∈ primeCut K n ↔ absNorm P.val ≤ n := Set.Finite.mem_toFinset _

theorem primeNormWeight_cut {j n : ℕ} (hj : j ≤ n) :
    primeNormWeight K j =
      ∑ P ∈ primeCut K n with absNorm P.val = j, Complex.log (absNorm P.val) := by
  let S := (primeCut K n).filter fun P => absNorm P.val = j
  let X := {P : PrimeIdeal K // absNorm P.val = j}
  let e : X ≃ ↥S :=
    Equiv.subtypeEquivRight fun P => by
      simp only [S, mem_filter, mem_primeCut]
      exact ⟨fun h => ⟨h.le.trans hj, h⟩, And.right⟩
  have h := e.tsum_eq (fun P : ↥S => Complex.log (absNorm P.val.val))
  exact h.trans ((tsum_fintype (fun P : ↥S => Complex.log (absNorm P.val.val))).trans
    (sum_attach S (fun P => Complex.log (absNorm P.val))))

theorem thetaError_cut (n : ℕ) :
    thetaError K n = (∑ P ∈ primeCut K n, Complex.log (absNorm P.val)) - (n : ℂ) := by
  have hf (P : PrimeIdeal K) (hP : P ∈ primeCut K n) : absNorm P.val ∈ Icc 1 n :=
    mem_Icc.mpr ⟨(prime_norm_gt_one K P).le, (mem_primeCut K P n).mp hP⟩
  unfold thetaError
  congr 1
  rw [← sum_fiberwise_of_maps_to (g := fun P : PrimeIdeal K => absNorm P.val) hf]
  exact sum_congr rfl fun j hj => primeNormWeight_cut K (mem_Icc.mp hj).2

noncomputable def degreeOneCut (n : ℕ) :=
  (primeCut K n).filter fun P => P.val.inertiaDeg ℤ = 1

noncomputable def higherDegreeCut (n : ℕ) :=
  (primeCut K n).filter fun P => P.val.inertiaDeg ℤ ≠ 1

noncomputable def degreeOneError (n : ℕ) : ℂ :=
  (∑ P ∈ degreeOneCut K n, Complex.log (absNorm P.val)) - (n : ℂ)

noncomputable def higherDegreeMass (n : ℕ) : ℝ :=
  ∑ P ∈ higherDegreeCut K n, Real.log (absNorm P.val)

theorem thetaError_degrees (n : ℕ) :
    thetaError K n = degreeOneError K n + (higherDegreeMass K n : ℂ) := by
  rw [thetaError_cut, degreeOneError, higherDegreeMass, Complex.ofReal_sum]
  have he (P : PrimeIdeal K) : (Real.log (absNorm P.val) : ℂ) = Complex.log (absNorm P.val) := by
    rw [Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast]
  simp_rw [he]
  rw [degreeOneCut, higherDegreeCut, ← sum_filter_add_sum_filter_not
    (s := primeCut K n) (fun P => P.val.inertiaDeg ℤ = 1) (fun P => Complex.log (absNorm P.val))]
  ring

end FormalDerivativeRiemann.Dedekind
