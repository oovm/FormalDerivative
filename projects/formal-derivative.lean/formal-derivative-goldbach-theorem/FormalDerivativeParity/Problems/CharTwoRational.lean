import FormalDerivativeParity.Problems.FixedSumTransport

/-!
# 特征二有限域上的固定和乘法导子

固定目标，先在同一个一次因子下平移平方，令搭档的次首项遍历底域。
再对搭档使用乘积方程，消去所有一次式的额外读数。
-/

namespace FormalDerivativeParity.CharTwoRational

open Polynomial F2Leading
open F2Rational (Rigid powers)

noncomputable section

variable {k : Type*} [Field k] [Finite k] [CharP k 2]
variable {H : k[X]} {D : k[X] → RatFunc k} {j m : ℕ}
local notation "K" => RatFunc k
local notation "ι" => algebraMap k[X] K

open FixedSumTransport (row rigid_of_cover)

/-- Every square displacement is invisible on the product X^j (X+u)^2. -/
private theorem square_zero (hw : D ∈ F2Rational.residual H (j + 2)) (t : k) :
    D (X ^ (j + 2) + C t * X ^ j) = 0 := by
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective (frobenius_inj k 2) t
  rw [frobenius_def] at hu
  have eq : X ^ (j + 2) + C t * X ^ j = X ^ j * (X + C u) ^ 2 := by
    rw [← hu, map_pow, CharTwo.add_sq, pow_add]; ring
  have ml := monic_X_add_C u
  have ms := ml.pow 2
  have ds : ((X + C u) ^ 2).natDegree = 2 := by rw [natDegree_pow, natDegree_X_add_C, mul_one]
  have z : D ((X + C u) ^ 2) = 0 := by
    rw [sq] at ds ms ⊢
    rw [hw.2.2.1 _ _ ml ml (Or.inl ⟨ms, by omega⟩), CharTwo.add_self_eq_zero]
  rw [eq, hw.2.2.1 _ _ (monic_X_pow _) ms (Or.inl
    ⟨(monic_X_pow _).mul ms, by rw [(monic_X_pow _).natDegree_mul ms, natDegree_X_pow, ds]⟩),
    z, powers hw _ (by omega), mul_zero, mul_zero, add_zero]

/-- Fix b. For any desired next factor X+a, find a partner P of degree j+2.
The difference of readings is a multiple of X^j, one degree below the boundary. -/
theorem square_partner (hH : H.Monic) (dH : H.natDegree = j + 2 + 1)
    (hw : D ∈ F2Rational.residual H (j + 2)) (a : k) :
    let b := H.coeff (j + 2) - 1
    let U := H - (X + C b) * X ^ (j + 2)
    ∃ (P : k[X]) (t : k), P.Monic ∧ P.natDegree = j + 2 ∧
      (H - (X + C a) * P).Monic ∧ (H - (X + C a) * P).natDegree = j + 2 ∧
      D U - D P = ι (C t * X ^ j) * D (X + C b) := by
  intro b U
  let t := a - (H.coeff (j + 2) - U.coeff (j + 1) - 1)
  let A : k[X] := X ^ (j + 2) + C t * X ^ j
  have low : (C t * X ^ j).natDegree ≤ j := by
    apply natDegree_mul_le.trans
    simp
  have ma : A.Monic := (monic_X_pow _).add_of_left (by
    rw [degree_X_pow]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (show (C t * X ^ j).natDegree < j + 2 from by omega)))
  have da : A.natDegree = j + 2 := by
    unfold A
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega), natDegree_X_pow]
  have at_b (B : k[X]) (mb : B.Monic) (db : B.natDegree = j + 2)
      (cb : B.coeff (j + 1) = 0) :
      (H - (X + C b) * B).Monic ∧ (H - (X + C b) * B).natDegree = j + 2 := by
    have e := alignAt hH dH mb db
    dsimp only at e
    rw [coeff_X_mul, cb, sub_zero] at e
    exact e
  have u := at_b _ (monic_X_pow _) (natDegree_X_pow _) (by simp [coeff_X_pow])
  have p := at_b A ma da (by
    unfold A
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (p := C t * X ^ j) (by omega)]
    simp [coeff_X_pow])
  let P := H - (X + C b) * A
  have cp : P.coeff (j + 1) = U.coeff (j + 1) - t := by
    have e : P = U - (C t * X ^ (j + 1) + C (b * t) * X ^ j) := by
      unfold P U A
      rw [map_mul, pow_succ X j]; ring
    rw [e, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul]
    simp [coeff_X_pow]
  have pp := alignAt hH dH p.1 p.2
  dsimp only at pp
  have ea : H.coeff (j + 2) - (X * P).coeff (j + 2) - 1 = a := by
    rw [coeff_X_mul, cp]; unfold t; ring
  change (H - (X + C (H.coeff (j + 2) - (X * P).coeff (j + 2) - 1)) * P).Monic ∧
    (H - (X + C (H.coeff (j + 2) - (X * P).coeff (j + 2) - 1)) * P).natDegree = j + 2 at pp
  rw [ea] at pp
  refine ⟨P, t, p.1, p.2, pp.1, pp.2, ?_⟩
  have ru := row hw (monic_X_pow _) (natDegree_X_pow _) (by omega) u.1 u.2
  have rp := row hw ma da (by omega) p.1 p.2
  rw [powers hw _ le_rfl, mul_zero, zero_add] at ru
  rw [show D A = 0 from square_zero hw t, mul_zero, zero_add] at rp
  change ι A * D (X + C b) = D H - D P at rp
  change ι (X ^ (j + 2)) * D (X + C b) = D H - D U at ru
  unfold A at rp
  rw [map_add, add_mul] at rp
  linear_combination ru - rp

/-- No local condition on H is needed for this algebraic identity. -/
theorem rigid (hH : H.Monic) (dH : H.natDegree = m + 1) (hm : 2 ≤ m) : Rigid H m := by
  apply rigid_of_cover hH dH hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  intro D hw V short
  let b := H.coeff (j + 2) - 1
  refine ⟨H - (X + C b) * X ^ (j + 2), ?_⟩
  intro c
  obtain ⟨P, t, mp, dp, mq, dq, delta⟩ := square_partner hH dH hw c
  refine ⟨P, mp, dp, mq, dq, ?_⟩
  have ds : (X * (C t * X ^ j)).natDegree < j + 2 := by
    have z := natDegree_mul_le (p := (C t : k[X])) (q := X ^ j)
    have v := natDegree_mul_le (p := (X : k[X])) (q := C t * X ^ j)
    rw [natDegree_C, natDegree_X_pow] at z
    rw [natDegree_X] at v
    omega
  have e := short _ ds b
  rw [map_mul, mul_assoc, ← delta] at e
  exact e

theorem finrank_readings (hH : H.Monic) (dH : H.natDegree = m + 1) (hm : 2 ≤ m) :
    Module.finrank K (F2Rational.readings H m) = 1 + Nat.card {Q // Good H m Q} :=
  F2Rational.finrank_of_rigid hH dH (by omega) (rigid hH dH hm)

theorem hasGoldbach_iff_extra (hH : H.Monic) (dH : H.natDegree = m + 1) (hm : 2 ≤ m) :
    HasGoldbachAtDegree H m ↔ 1 < Module.finrank K (F2Rational.readings H m) :=
  F2Rational.hasGoldbach_of_rigid_iff hH dH (by omega) (rigid hH dH hm)

end

end FormalDerivativeParity.CharTwoRational
