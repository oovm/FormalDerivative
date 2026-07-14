import FormalDerivativeSylvester.ModPContradictions

/-!
# 五素位局部行的阶与代入障碍

若 `P | T-1`，则 `T≡1 (mod P)`，从而 `P | σ(T,2)-1`。
一旦又有 `P | σ(T,2)`，就得到 `P | 1`，这在 `P` 不可约时不可能。
该矛盾专门排除 `σ(P²)=T` 且 `P` 出现在大点行中的配置。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 几何和的下一幂减一可被 `X-1` 整除。 -/
theorem pow_succ_sub_one_dvd_of_dvd_geomSum
    {P X : F2Poly} {n : ℕ} (h : P ∣ geomSum X n) :
    P ∣ X ^ (n + 1) - 1 := by
  rw [← sub_one_mul_geomSum_eq_pow_succ_sub_one X n]
  exact h.mul_left (X - 1)

/-- `P | T-1` 与 `P | σ(T,2)` 不能同时成立。 -/
theorem not_dvd_geomSum_two_of_dvd_sub_one
    {P T : F2Poly} (hP : Irreducible P)
    (hPT : P ∣ T - 1) (hPG : P ∣ geomSum T 2) : False := by
  have hPTadd : P ∣ T + 1 := by
    rwa [← CharTwo.sub_eq_add]
  have hGsub : P ∣ geomSum T 2 - 1 := by
    rw [geomSum_two_eq]
    have heq : T ^ 2 + T + 1 - 1 = T * (T + 1) := by ring
    rw [heq]
    exact hPTadd.mul_left T
  have hone : P ∣ 1 := by
    have hsub := dvd_sub hPG hGsub
    have heq : geomSum T 2 - (geomSum T 2 - 1) = 1 := by ring
    rwa [heq] at hsub
  exact hP.not_isUnit (isUnit_of_dvd_one hone)

/-- 若 `σ(P²)=T`，则 `P` 不能整除 `σ(T²)`。 -/
theorem not_dvd_geomSum_T_two_of_geomSum_P_two_eq_T
    {P T : F2Poly} (hP : Irreducible P)
    (hEqP : geomSum P 2 = T) (hPG : P ∣ geomSum T 2) : False := by
  have hPsub : P ∣ T - 1 := by
    rw [← hEqP, geomSum_two_eq]
    exact ⟨P + 1, by ring⟩
  exact not_dvd_geomSum_two_of_dvd_sub_one hP hPsub hPG

end

end FormalDerivativeSylvester
