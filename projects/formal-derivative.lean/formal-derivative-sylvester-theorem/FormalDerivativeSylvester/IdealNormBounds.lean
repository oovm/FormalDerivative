import FormalDerivativeSylvester.IdealNorm

/-!
# 奇理想范数的基本下界

若 `J ∣ I`，则 `NJ ∣ NI`。因此 `NI` 为奇时，每个因子理想的范数都是奇数。
非单位理想的范数大于一，故其奇范数至少为三；若还模四余一，则至少为五。
这些下界不要求理想主生成，也不要求类数为一。
-/

namespace FormalDerivativeSylvester

open Ideal

noncomputable section

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  [Ring.HasFiniteQuotients R]

/-- 整除奇范数理想的理想也有奇范数。 -/
theorem odd_absNorm_of_dvd_absNorm_odd
    {I J : Ideal R} (hJI : J ∣ I) (hI0 : I ≠ ⊥)
    (hIodd : Odd (Ideal.absNorm I)) : Odd (Ideal.absNorm J) := by
  have hIJ : I ≤ J := Ideal.dvd_iff_le.mp hJI
  have hdvd : Ideal.absNorm J ∣ Ideal.absNorm I :=
    Ideal.absNorm_dvd_absNorm_of_le hIJ
  obtain ⟨k, hk⟩ := hIodd
  have hJpos : 0 < Ideal.absNorm J := by
    by_contra h
    have hJ0 : Ideal.absNorm J = 0 := by omega
    have hJbot : J = ⊥ := Ideal.absNorm_eq_zero_iff.mp hJ0
    subst J
    have hIbot : I = ⊥ := zero_dvd_iff.mp hJI
    exact hI0 hIbot
  have hJodd : Ideal.absNorm J % 2 = 1 := by
    by_contra h
    have hEven : 2 ∣ Ideal.absNorm J := by omega
    have h2I : 2 ∣ Ideal.absNorm I := dvd_trans hEven hdvd
    have hI0mod : Ideal.absNorm I % 2 = 0 := Nat.mod_eq_zero_of_dvd h2I
    omega
  exact Nat.odd_iff.mpr hJodd

/-- 非单位理想的范数大于一。 -/
theorem one_lt_absNorm_of_ne_top {J : Ideal R} (hJ0 : J ≠ ⊥) (hJtop : J ≠ ⊤) :
    1 < Ideal.absNorm J := by
  have hne1 : Ideal.absNorm J ≠ 1 := by
    intro h
    exact hJtop (Ideal.absNorm_eq_one_iff.mp h)
  have hpos : 0 < Ideal.absNorm J :=
    Nat.pos_of_ne_zero (fun h => hJ0 (Ideal.absNorm_eq_zero_iff.mp h))
  omega

/-- 非单位理想的奇范数至少为三。 -/
theorem three_le_absNorm_of_odd_of_ne_top {J : Ideal R}
    (hJ0 : J ≠ ⊥) (hJtop : J ≠ ⊤) (hJodd : Odd (Ideal.absNorm J)) :
    3 ≤ Ideal.absNorm J := by
  have hgt := one_lt_absNorm_of_ne_top hJ0 hJtop
  obtain ⟨k, hk⟩ := hJodd
  omega

/-- 模四余一的非单位理想范数至少为五。 -/
theorem five_le_absNorm_of_mod_four_one_of_ne_top {J : Ideal R}
    (hJ0 : J ≠ ⊥) (hJtop : J ≠ ⊤) (hJ4 : Ideal.absNorm J % 4 = 1) :
    5 ≤ Ideal.absNorm J := by
  have hgt := one_lt_absNorm_of_ne_top hJ0 hJtop
  omega

end

end FormalDerivativeSylvester
