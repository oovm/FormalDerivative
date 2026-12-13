import FormalDerivativeRiemann.DedekindSeriesBoundary
import FormalDerivativeRiemann.FloorCountMellin

/-! For the rational field, the norm determines the ideal. Match each coefficient before comparing continuations. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem rational_span_norm (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

theorem rational_norm_unique {n : ℕ} (hn : n ≠ 0) {I : Ideal (𝓞 ℚ)}
    (he : Ideal.absNorm I = n) : I = Ideal.span {(n : 𝓞 ℚ)} := by
  have h := Ideal.span_singleton_absNorm_le I
  rw [he] at h
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr h
  have hm := rational_span_norm n
  rw [hJ,map_mul,he] at hm
  have hu : Ideal.absNorm J = 1 := mul_left_cancel₀ hn (hm.trans (mul_one n).symm)
  rw [hJ,Ideal.absNorm_eq_one_iff.mp hu]
  simp

theorem rational_norm_count {n : ℕ} (hn : n ≠ 0) : normCount ℚ n = 1 := by
  let X := {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n}
  let _ : Unique X := {
    default := ⟨Ideal.span {(n : 𝓞 ℚ)},rational_span_norm n⟩
    uniq := fun I => Subtype.ext (rational_norm_unique hn I.property) }
  rw [normCount_apply ℚ hn, show Nat.card X = 1 from Nat.card_unique, Nat.cast_one]

theorem rational_series {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [← normCount_LSeries, ← LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  exact rational_norm_count hn

end FormalDerivativeRiemann.Dedekind
