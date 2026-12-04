import FormalDerivativeSylvester.PrimeSupport

/-!
# 局部因子和的素位读数

`geomSum P a = 1 + P + … + P^a` 模 `P` 恒为一，所以 `P` 不整除它。
若它的规范因子表只含另一个不可约多项式 `Q`，首一性进一步给出它等于 `Q^b`。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid

noncomputable section

/-- 局部除数和 `1 + P + … + P^a`。 -/
def geomSum (P : F2Poly) (a : ℕ) : F2Poly :=
  ∑ i ∈ Finset.range (a + 1), P ^ i

@[simp] theorem geomSum_zero (P : F2Poly) : geomSum P 0 = 1 := by
  simp [geomSum]

theorem geomSum_succ (P : F2Poly) (a : ℕ) :
    geomSum P (a + 1) = geomSum P a + P ^ (a + 1) := by
  rw [geomSum, Finset.sum_range_succ]
  rfl

/-- 每个 `P^i`（`i>0`）都在 `(P)` 中。 -/
theorem P_dvd_pow_succ (P : F2Poly) (i : ℕ) : P ∣ P ^ (i + 1) :=
  ⟨P ^ i, by rw [pow_succ]; ring⟩

/-- `S(P,a)` 模 `P` 等于 `1`。 -/
theorem geomSum_sub_one_mem_span (P : F2Poly) (a : ℕ) :
    geomSum P a - 1 ∈ Ideal.span ({P} : Set F2Poly) := by
  rw [Ideal.mem_span_singleton]
  induction a with
  | zero => simp
  | succ a ih =>
      rw [geomSum_succ]
      have hpow : P ∣ P ^ (a + 1) := P_dvd_pow_succ P a
      have hsub : geomSum P a + P ^ (a + 1) - 1 =
          (geomSum P a - 1) + P ^ (a + 1) := by ring
      rw [hsub]
      exact dvd_add ih hpow

/-- `P` 不整除 `S(P,a)`。 -/
theorem not_dvd_geomSum_self (hP : Irreducible P) (a : ℕ) : ¬P ∣ geomSum P a := by
  intro hdvd
  have hsub : P ∣ geomSum P a - 1 := Ideal.mem_span_singleton.mp (geomSum_sub_one_mem_span P a)
  have hone : P ∣ 1 := by
    have h := dvd_sub hdvd hsub
    simpa using h
  exact hP.not_isUnit (isUnit_of_dvd_one hone)

/-- 局部和非零。 -/
theorem geomSum_ne_zero (hP : Irreducible P) (a : ℕ) : geomSum P a ≠ 0 := by
  intro hzero
  exact not_dvd_geomSum_self hP a (hzero ▸ dvd_zero P)

/-- 局部和首一：最高项 `P^a` 首一，其余项次数严格较低。 -/
theorem geomSum_monic (hP : Irreducible P) (hPM : P.Monic) (a : ℕ) :
    (geomSum P a).Monic := by
  induction a with
  | zero => simpa using monic_one
  | succ a ih =>
      rw [geomSum_succ]
      have hPpow : (P ^ (a + 1)).Monic := hPM.pow (a + 1)
      have hlt : (geomSum P a).natDegree < (P ^ (a + 1)).natDegree := by
        have hPdeg : 0 < P.natDegree := by
          by_contra hdeg
          have h0 : P.natDegree = 0 := by omega
          exact hP.not_isUnit ((hPM.natDegree_eq_zero).mp h0 ▸ isUnit_one)
        have hsumdeg : (geomSum P a).natDegree ≤ a * P.natDegree := by
          calc
            (geomSum P a).natDegree ≤ Finset.sup (Finset.range (a + 1))
                (fun i => (P ^ i).natDegree) := natDegree_sum_le _ _
            _ ≤ a * P.natDegree := by
              rw [Finset.sup_le_iff]
              intro i hi
              have hi' : i ≤ a := by simpa using Finset.mem_range.mp hi
              rw [natDegree_pow]
              exact Nat.mul_le_mul_right P.natDegree hi'
        rw [natDegree_pow]
        nlinarith
      exact hPpow.add_of_right (degree_lt_degree hlt)

/-- 若 `S(P,a)` 的规范因子只有 `Q`，则 `S(P,a)=Q^b`。 -/
theorem eq_pow_of_normalizedFactors_only (hP : Irreducible P) (hPM : P.Monic)
    (a b : ℕ) (Q : F2Poly)
    (honly : ∀ R ∈ normalizedFactors (geomSum P a), R = Q)
    (hcard : (normalizedFactors (geomSum P a)).card = b) :
    geomSum P a = Q ^ b := by
  have hrep : normalizedFactors (geomSum P a) = Multiset.replicate b Q := by
    rw [← hcard]
    exact Multiset.eq_replicate_of_mem honly
  have hlead := leadingCoeff_mul_prod_normalizedFactors (geomSum P a)
  have hGM : (geomSum P a).Monic := geomSum_monic hP hPM a
  rw [hGM.leadingCoeff, C_1, one_mul, hrep, Multiset.prod_replicate] at hlead
  exact hlead.symm

end

end FormalDerivativeSylvester
