import FormalDerivativeRiemann.DedekindPrimeWindowCriterion
import FormalDerivativeRiemann.DedekindReductionTable

/-!
# 素数范数的对数矩由固定整基的乘法表逐项给出
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

open Ideal Finset
open scoped Classical

theorem higherWeight_at_prime {p : ℕ} (hp : p.Prime) : higherWeight K p = 0 := by
  unfold higherWeight
  refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
  intro x
  have he := x.property
  change absNorm (x.val.1.val ^ (x.val.2+1)) = p at he
  rw [map_pow] at he
  have hx : x.val.2 = 0 := by
    by_contra h
    exact (Nat.Prime.not_prime_pow (x := absNorm x.val.1.val)
      (show 2 ≤ x.val.2+1 by omega)) (he.symm ▸ hp)
  simp [hx]

theorem normMangoldt_at_prime {p : ℕ} (hp : p.Prime) :
    ‖normMangoldt K p‖ = (linearMultiplicity K p : ℝ) * Real.log p := by
  have he : ((primeCut K p).filter fun P => absNorm P.val = p) = linearPrimes K p := by
    ext P
    rw [mem_filter, mem_primeCut, linearPrimes_iff_prime_norm K hp]
    exact ⟨And.right,fun h => ⟨h.le,h⟩⟩
  rw [normMangoldt_split, higherWeight_at_prime K hp, add_zero,
    primeNormWeight_cut K (le_refl p), he]
  have hs : ∀ P ∈ linearPrimes K p, Complex.log (absNorm P.val) = Complex.log p :=
    fun P hP => by rw [(linearPrimes_iff_prime_norm K hp P).mp hP]
  rw [sum_congr rfl hs, sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _),
    norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
  rfl

variable {K} {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K))

noncomputable def tableMoment (c : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ momentWindow c n with p.Prime,
    (Nat.card {v : ι → ZMod p // TableSolution b p v} : ℝ) *
      (Real.log p)^(n+1) / (p:ℝ)^c

theorem primeWindowMoment_eq_table (c : ℝ) (n : ℕ) :
    primeWindowMoment K c n = tableMoment b c n := by
  apply sum_congr rfl
  intro p hp
  have h := (mem_filter.mp hp).2
  rw [momentTerm, ite_eq_right h.ne_zero, normMangoldt_at_prime K h,
    linearMultiplicity_table b h, pow_succ]
  ring

theorem right_half_iff_table_moment :
    (∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0) ↔
    ∀ a : ℝ, 1/2 < a → ∃ᶠ c : ℕ in atTop,
      ∀ᶠ n : ℕ in atTop, (n.factorial:ℝ)/(c-1:ℝ)^(n+1) - n.factorial/(c-a)^(n+1) ≤
        tableMoment b c n := by
  simpa only [primeWindowMoment_eq_table b] using right_half_iff_prime_window K

end FormalDerivativeRiemann.Dedekind
