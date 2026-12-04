import FormalDerivativeSylvester.LocalFactors

/-!
# 奇数段几何和的同余排斥

若 `S = 1 + Q + … + Q^n`，则 `S ≡ 1 (mod Q)`。因此
`1 + S + … + S^(2m)` 在模 `Q` 下是 `2m+1` 个 `1` 的和，在 `𝔽₂` 中等于 `1`，
不可能被 `Q` 整除。这是 Gallardo–Rahavandrainy Lemma 2.4 的多项式形式。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- **Lemma 2.4。** `Q` 不整除 `1+S+…+S^(2m)`，其中 `S=σ(Q^n)`。 -/
theorem not_dvd_sum_geomSum_pow_odd (hQ : Irreducible Q) (n m : ℕ) :
    ¬ Q ∣ ∑ i ∈ Finset.range (2 * m + 1), (geomSum Q n) ^ i := by
  let q := Ideal.span ({Q} : Set F2Poly)
  let π : F2Poly →+* F2Poly ⧸ q := Ideal.Quotient.mk q
  have hQzero : π Q = 0 := by
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl Q))
  have hSsub : Q ∣ geomSum Q n - 1 :=
    Ideal.mem_span_singleton.mp (geomSum_sub_one_mem_span Q n)
  have hSsubzero : π (geomSum Q n - 1) = 0 := by
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hSsub)
  have hSone : π (geomSum Q n) = 1 := by
    have hmap := map_sub π (geomSum Q n) 1
    rw [hSsubzero, map_one] at hmap
    exact sub_eq_zero.mp hmap.symm
  have hsum : π (∑ i ∈ Finset.range (2 * m + 1), (geomSum Q n) ^ i) = 1 := by
    rw [map_sum]
    calc
      ∑ i ∈ Finset.range (2 * m + 1), π ((geomSum Q n) ^ i) =
          ∑ _i ∈ Finset.range (2 * m + 1), (1 : F2Poly ⧸ q) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_pow, hSone, one_pow]
      _ = 1 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        let f : ZMod 2 →+* F2Poly ⧸ q := (Ideal.Quotient.mk q).comp (Polynomial.C)
        have hodd : Odd (2 * m + 1) := ⟨m, by omega⟩
        have hcast : ((2 * m + 1 : ℕ) : ZMod 2) = 1 :=
          ZMod.natCast_eq_one_iff_odd.mpr hodd
        have hf := congrArg f hcast
        rw [map_natCast, map_one] at hf
        exact hf
  intro hdvd
  have hzero : π (∑ i ∈ Finset.range (2 * m + 1), (geomSum Q n) ^ i) = 0 := by
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
  rw [hsum] at hzero
  have h1mem : (1 : F2Poly) ∈ q := Ideal.Quotient.eq_zero_iff_mem.mp hzero
  have hQdvd1 : Q ∣ 1 := Ideal.mem_span_singleton.mp h1mem
  exact hQ.not_isUnit (isUnit_of_dvd_one hQdvd1)

end

end FormalDerivativeSylvester
